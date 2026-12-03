// Candidate search only. Exact fixed-size witnesses are checked separately.
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <string>
#include <vector>

static mpz_class previous_prime(const mpz_class& cap) {
    mpz_class x=cap;
    if(mpz_even_p(x.get_mpz_t())) --x;
    while(mpz_probab_prime_p(x.get_mpz_t(),25)==0) x-=2;
    return x;
}

int main(int argc, char** argv) {
    if(argc!=3) return 2;
    unsigned lo=std::stoul(argv[1]), hi=std::stoul(argv[2]);
    const unsigned cutoff=30000;
    std::vector<unsigned> primes;
    std::vector<bool> composite(cutoff+1);
    for(unsigned i=2;i<=cutoff;i++) if(!composite[i]) {
        primes.push_back(i);
        if(i<=cutoff/i) for(unsigned j=i*i;j<=cutoff;j+=i) composite[j]=true;
    }
    int t,s,ae,af; std::map<mpz_class,mpz_class> cache;
    while(std::cin>>t>>s>>ae>>af) {
        if(t<int(lo)||t>int(hi)) continue;
        mpz_class e,d,dd;
        mpz_ui_pow_ui(e.get_mpz_t(),3,t);
        mpz_ui_pow_ui(d.get_mpz_t(),2,ae);
        mpz_ui_pow_ui(dd.get_mpz_t(),2,af);
        mpz_class ee=e*27;
        mpz_class cap=std::min(d,e), cap2=std::min(dd,ee);
        if(!cache.count(cap)) cache[cap]=previous_prime(cap);
        if(!cache.count(cap2)) cache[cap2]=previous_prime(cap2);
        mpz_class p=cache[cap],q=cache[cap2];
        for(unsigned c: {16u,27u,32u}) {
            if(cap2!=c*cap) continue;
            mpz_class delta=q-c*p;
            if(delta==0) continue;
            mpz_class D=q+c*p, rem=D, R=1; std::vector<mpz_class> components;
            for(unsigned prime:primes) {
                if(!mpz_divisible_ui_p(rem.get_mpz_t(),prime)) continue;
                mpz_class power=1; unsigned v=0;
                while(mpz_divisible_ui_p(rem.get_mpz_t(),prime)) {
                    rem/=prime; power*=prime; ++v; if(v%2==0) R*=prime;
                }
                components.push_back(power);
            }
            if(rem>1) components.push_back(rem);
            // Use the R2 progression as a guaranteed subset, no integer-size narrowing.
            mpz_class step=D/R, z=D/(R*R), ad=abs(delta), p1=p-1;
            mpz_class bound1=p1/step, bound2=p1/(ad*z);
            mpz_sqrt(bound2.get_mpz_t(),bound2.get_mpz_t());
            mpz_class J=std::min(bound1,bound2);
            std::cout<<t<<' '<<s<<' '<<ae<<' '<<af<<' '<<c<<' '<<p<<' '<<q<<' '<<delta<<' '<<J<<' '<<R<<' ';
            for(auto &u:components) std::cout<<u<<',';
            std::cout<<'\n'<<std::flush;
        }
    }
}
