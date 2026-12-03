"""Exact powers and ceiling logs. Keep one actual epoch for each modulus pair."""
import sys

def cases(high):
    powers = [2**h for h in range(5,15)]
    bases = {s: (3**s).bit_length() for s in powers}
    for t in range(4,high+1):
        seen = set()
        for s in powers:
            if (s+t)%3 or s<=t+3: continue
            ae=(3**(s+t)).bit_length()-bases[s]
            af=(3**(s+t+3)).bit_length()-bases[s]
            cap=min(2**ae,3**t)
            cap2=min(2**af,3**(t+3))
            if (cap,cap2) in seen: continue
            seen.add((cap,cap2))
            if any(c*cap==cap2 for c in [16,27,32]):
                yield t,s,ae,af
if __name__=='__main__':
    for row in cases(int(sys.argv[1])): print(*row)
