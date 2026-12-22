// g++ -std=c++17 -O2 -Wall -Wextra finite.cpp -o finite && ./finite
// No floating point, no primality assumptions. Compare two exact sorted lists.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
constexpr U B=U(1)<<54;
std::vector<U> primes, by_primes, by_residues;

// First list, from primes with all allowed exponents. Insert 1 as well.
void append(U n, std::size_t start){
    by_primes.push_back(n);
    for(std::size_t j=start;j<primes.size();++j){
        U p=primes[j], cube=p*p*p;
        if(cube>B/n) break;
        U x=n*cube;
        for(;;){
            append(x,j+1);
            if(x>B/p) break;
            x*=p;
        }
    }
}
int main(){
    constexpr U R=1<<18; // R^3=B
    std::vector<bool> composite(R+1,false);
    for(U p=2;p<=R;p++) if(!composite[p]){
        primes.push_back(p);
        for(U k=p*p;k<=R;k+=p) composite[k]=true;
    }
    append(1,0);
    std::sort(by_primes.begin(),by_primes.end());
    if(std::adjacent_find(by_primes.begin(),by_primes.end())!=by_primes.end()) return 2;
    // Second list: every e>=3 is 3u, 4+3u, or 5+3u. Extra duplicates are harmless.
    // Even the first failing powers are < 2^60.
    for(U c=1;c*c*c*c*c<=B;++c){
        U c5=c*c*c*c*c;
        for(U b=1;b*b*b*b<=B/c5;++b){
            U w=b*b*b*b*c5;
            for(U a=1;a*a*a<=B/w;++a) by_residues.push_back(a*a*a*w);
        }
    }
    std::sort(by_residues.begin(),by_residues.end());
    by_residues.erase(std::unique(by_residues.begin(),by_residues.end()),by_residues.end());
    if(by_primes!=by_residues) return 3;
    std::cout<<"inclusive bound = "<<B<<"\nprime count = "<<primes.size()
             <<"\n3-full count (includes 1) = "<<by_primes.size()
             <<"\nfirst = "<<by_primes.front()<<", last = "<<by_primes.back()
             <<"\ntwo exact lists identical\n";
    U min_gap=B, hits=0;
    for(std::size_t j=1;j<by_primes.size();++j){
        U x=by_primes[j-1],y=by_primes[j];
        min_gap=std::min(min_gap,y-x);
        if(y-x==1){ ++hits; std::cout<<"pair "<<x<<" "<<y<<"\n"; }
    }
    std::cout<<"minimum gap = "<<min_gap<<"\nconsecutive pairs = "<<hits<<"\n";
    return hits?1:0;
}
