# Balanced additive complements with a bounded representation function

**Research manuscript for review.** The question considered here is Erdős–Sárközy problem #1145. For infinite sets of positive integers $A=\{a_1<a_2<\cdots\}$ and $B=\{b_1<b_2<\cdots\}$, put
$$
r_{A,B}(n)=\#\{(a,b)\in A\times B:a+b=n\}.
$$

**Theorem.** There exist $A,B$ such that $a_n/b_n\to1$, every sufficiently large integer belongs to $A+B$, and $\sup_n r_{A,B}(n)<\infty$. With the constants below one may take $r_{A,B}(n)<10^7C^2$.

The construction gives a negative answer to the two-set question. The diagonal case $A=B$ is the Erdős–Turán conjecture and remains a separate question. A finite modification giving a basis for all nonnegative integers is described in §7. [Erdős problem #1145](https://www.erdosproblems.com/1145)

The proof pairs the blocks of $A$ and $B$ so that corresponding terms have nearly equal size. Within a block the two sets use complementary binary positions in their low base-four digits. Two restrictions on the high part of each term limit how many different blocks can contribute to a given sum. The first restriction detects a small summand in the digits of a sum (§5). The second rules out two widely separated choices of prefix length for the same sum (§6.2).

## 1. Digit sets, tags and blocks

For $k\ge0$, let $D_A(k)$ be the integers $d$ with $0\le d<4^k$ whose $k$ base-four digits, with leading zeros allowed, all belong to $\{0,1\}$. Put $D_B(k)=2D_A(k)$. Each integer in $[0,4^k-1]$ has a unique decomposition into one digit word of each kind. At each base-four position the low binary bit belongs to $A$ and the high bit to $B$. For unequal lengths, padding the shorter word with zeros preserves uniqueness on the set of attainable sums. Prefixes and suffixes of a word belong to the digit set of their respective length and kind.

Fix
$$
 K=48,\qquad S=4^K,\qquad L_*=4S,\qquad
 T=20L_*,\qquad C=1000T,\qquad w_0=1001.
$$
Write $\mathcal D$ for the residues modulo $S$ of
$$
(D_A(K)-D_A(K))\ \cup\ (D_B(K)-D_B(K)).
$$
Each difference is determined by $K$ choices from $\{-1,0,1\}$, with an additional factor 2 for the second set, so $|\mathcal D|\le2\cdot3^K$. All residues in this manuscript use the least nonnegative representative unless a congruence is indicated.

Call an integer tag $H$ **admissible** when each integer in the following list has residue outside $\mathcal D$ modulo $S$.

1. $H$ and $H+1$.
2. $\lfloor (Z+1)H/Z\rfloor-C+\eta$ for $Z=1,4$ and every integer $-12\le\eta\le12$.

Admissibility depends only on the residue of $H\bmod L_*$. Increasing $H$ by $4S$ increases $2H$ by $8S$ and $\lfloor5H/4\rfloor$ by $5S$. At most $816\cdot3^K$ of the $L_*$ residues fail. Indeed the first test excludes at most $2\cdot4\cdot2\cdot3^K$. For fixed $Z,\eta$, the unshifted floor in the second test increases strictly as $H$ runs from 0 to $4S-1$, with values in $[0,8S)$. A specified residue has at most eight preimages, giving at most $2\cdot25\cdot8\cdot2\cdot3^K$ additional failures. We shall use the weaker bound $1000\cdot3^K$.

Start at $i_0=1001^2$. For each $i\ge i_0$, let $w_i$ be the largest odd positive integer whose square is at most $i$, and put
$$
 m_i=2^{w_i},\qquad e_i=i-w_i,\qquad P_i=4^{e_i}.
$$
Thus $P_i m_i^2=4^i$. Consecutive values of $w_i$ differ by 0 or 2, and consecutive jump indices differ by $(w+2)^2-w^2=4w+4$.

For integers $0\le t<2Cm_i$, put
$$
 u_i(t)=Cm_i^2+(m_i-1)t,\qquad
 v_i(t)=Cm_i^2+(m_i+1)t.
$$
**Retain** $t$ if both $\lfloor u_i(t)/m_i^2\rfloor$ and $\lfloor v_i(t)/m_i^2\rfloor$ are admissible. Define
$$
\begin{aligned}
A_i&=\{P_i u_i(t)+d:t\text{ retained},\ d\in D_A(e_i)\},\\
B_i&=\{P_i v_i(t)+d:t\text{ retained},\ d\in D_B(e_i)\},\\
A&=\bigcup_{i\ge i_0}A_i,\qquad B=\bigcup_{i\ge i_0}B_i .
\end{aligned}
$$

## 2. Matching the increasing enumerations

Both blocks of index $i$ lie in $[C4^i,C4^{i+1})$. In fact their elements are bounded above by $(3C+2C/m_i+1/m_i^2)4^i<4C4^i$. Within each block, increasing $t$ puts all the values for the earlier parameter before those for the later one, since the low words are less than $P_i$. The retained parameters are identical on the two sides and each contributes $2^{e_i}$ values to each side. Terms of the same rank therefore have the same $i,t$. Their difference in absolute value is at most
$$
(2t+1)P_i=O(C4^i/m_i).
$$
Each term is at least $C4^i$. Section 3 gives a retained parameter in every block, so both sets are infinite, the block index tends to infinity with the rank, and $m_i\to\infty$. This proves $a_n/b_n\to1$.

## 3. Every sufficiently large integer is represented

**Interval lemma.** Let $p,q$ be coprime positive integers, $U\ge(T+1)q$, $V\ge(T+1)p$. Every integer
$$
(T+1)pq\le x\le Up+Vq-(T+1)pq
$$
has $T+1$ consecutive solutions to $pt+qs=x$ with $0\le t\le U,\ 0\le s\le V$, with consecutive solutions differing by $(q,-p)$.

To prove this, first note that if $U'\ge q-1$ and $V'\ge p-1$, the rectangle with these upper bounds represents $[pq,U'p+V'q-pq]$. Take $0\le s_0<p$ with $qs_0\equiv x\bmod p$, so $t_0=(x-qs_0)/p\ge0$. If $t_0>U'$, decrease $t_0$ by multiples of $q$ to reach $[U'-q+1,U']$, increasing $s_0$ by the corresponding multiples of $p$. At that point $qs=x-pt\le V'q-p$. Apply this rectangle claim to $x-Tpq$, $U'=U-Tq$, $V'=V-Tp$. Adding $Tp$ to the resulting $s$ gives one solution with $s\ge Tp,\ t\le U-Tq$. Its next $T$ translates by $(q,-p)$ remain in the original rectangle.

**3.1. Equal blocks.** For $\tfrac52C4^i\le n\le\tfrac{11}2C4^i$, use $A_i+B_i$. Split $n\bmod P_i$ into the two low words. With $m=m_i$, the remaining target in units of $P_i$, after removing the starting sum $2Cm^2$, lies between $\tfrac12 Cm^2-1$ and $\tfrac72 Cm^2$. The strides $p=m-1,q=m+1$ are coprime because $m$ is even. With $U=V=2Cm-1$, the largest increment is $2m(2Cm-1)$. The distances to both ends exceed $(T+1)(m^2-1)$, and $U,V\ge(T+1)(m+1)$, so the lemma applies.

**3.2–3.4. Adjacent blocks.** For $\tfrac{21}4C4^i\le n\le\tfrac{21}2C4^i$, use one term of index $i$ and one of index $i+1$. Take $P=\min(P_i,P_{i+1})$, split $n\bmod P$ between the two low words, and set the extra top digit of the longer word to zero. The table lists the strides $p,q$ in units of $P$, with the index $i$ term first.

| Change | Pair | $p,q$ |
|---|---|---|
| $w_{i+1}=w_i$ | $A_i,B_{i+1}$ | $m-1,\ 4(m+1)$ |
| $w_{i+1}=w_i+2$ | $A_i,B_{i+1}$ | $4(m-1),\ 4m+1$ |
| $w_{i+1}=w_i+2$ | $B_i,A_{i+1}$ | $4(m+1),\ 4m-1$ |

The first row is coprime. In either jump row a common factor divides 5 by subtraction. Since $m=2^{w_i}$ and $w_i$ is odd, $m\equiv2$ or $3\bmod5$, so neither $m-1$ nor $m+1$ is divisible by 5. Both jump rows are coprime and either suffices.

The starting sum is $5C4^i$ in the original units. A block of index $k$ allows an increment of at least $P_k(2Cm_k-1)(m_k-1)\ge1.8C4^k$. Together the two allow an increment of at least $9C4^i$. In all three rows $Ppq\le6\cdot4^i$, using $P=P_i/4$ in the jump rows. The distance of the target from the lower endpoint is at least $C4^i/4-P$ after rounding down to units of $P$, and the distance from the upper endpoint is at least $3.5C4^i$. Both exceed $(T+1)Ppq$. Each stride is at most $5m$, and each parameter upper bound is at least $2Cm-1\ge5m(T+1)$. This verifies the lemma's hypotheses.

**3.5–3.6. Retaining a solution.** In each use of the lemma, take the first $10L_*$ of its $T+1$ consecutive solutions and index them by $k=0,\ldots,10L_*-1$. Each parameter has two tag tests, giving four floor functions in total. The argument of each floor is $x_0+(\ell+\delta)k$ with $\ell\in\{1,-1,4,-4\}$ and $|\delta|\le16/m_i$. Indeed, at a block of width $m'$, each test has slope $\Delta t(m'\pm1)/(m')^2$. For equal blocks the parameter increments are $m+1,-(m-1)$. In the nonjump adjacent row they are $4(m+1),-(m-1)$, with width $m$ on both sides. In the jump rows the increments have magnitudes $4m\pm1,4(m\mp1)$ and the respective widths are $m,4m$. For example, in the nonjump adjacent case the smaller block's plus test has slope $4(m+1)^2/m^2=4+8/m+4/m^2$. Thus the uniform error bound used here is $16/m$. Expanding the two factors in every row gives this bound for both tag tests.

For integer $k$,
$$
 \lfloor x_0+(\ell+\delta)k\rfloor
 =\ell k+\lfloor x_0+\delta k\rfloor .
$$
Our starting width $m_i\ge2^{1001}>160L_*$ ensures $10L_*|\delta|<1$. Each of the four residual floors is monotone and changes at most once on the selected solutions. Together their breakpoints cut these $10L_*$ indices into at most five runs. On a run of length at least $2L_*$, all four residual floors are constant. Take **exactly $L_*$ consecutive indices** from that run. For a test of slope $\ell$, a residue modulo $L_*$ occurs at most $\gcd(|\ell|,L_*)\le4$ times on these indices. The number of rejected indices across the four tests is at most
$$
4\cdot4\cdot1000\cdot3^K=16000\cdot3^K<L_* \qquad(K=48).
$$
At least one solution survives on both sides.

**3.7. Joining the intervals.** In units of $C4^i$ the equal-block interval ends at $5.5$, beyond the next interval's start $5.25$. The adjacent interval ends at $10.5$, beyond the next equal-block interval's start $10$. Hence all integers at least $\tfrac52 C4^{i_0}$ are represented.

## 4. Reduction of the representation count

**4.1. The larger summand.** Fix $n$. In a representation, the larger summand lies in $[n/2,n]$, which meets at most two intervals $[C4^j,C4^{j+1})$. Fix its kind and index $j$ and write $i\le j$ for the smaller summand's index and $d=j-i$. We may count both orientations in a tie. In what follows, $D_{\rm big}$ denotes the digit set of the larger summand's kind.

**4.2. The exceptional adjacent pair.** For $d\ge2$, jump spacing implies $w_j-w_i\le2\lceil d/4\rceil\le d$, so $e_i\le e_j$. The only exception to that ordering occurs at $d=1$ with a jump, when $e_i=e_j+1$. Split $n\bmod P_j$ into the two low words of common length $e_j$. The extra digit of the smaller summand has at most two possibilities. For each choice the remaining equation has strides $p=4(m_i\pm1), q=4m_i\mp1$ and $\gcd(p,q)\le5$. The possible smaller parameters in $[0,2Cm_i-1]$ form a progression of step $q/\gcd(p,q)$. Its size, summed over the two digit choices, is at most $2(1+5(2Cm_i-1)/(4m_i-1))<10C$. We count this pair here and assume $e_i\le e_j$ henceforth.

**4.3. Low digits.** Modulo $P_i$, the two words have complementary binary positions. They add without carry and are fixed uniquely by $n\bmod P_i$. The remaining part of the larger summand's low word is $P_i h$ with $h\in D_{\rm big}(e_j-e_i)$.

**4.4. Detecting a tag.** Consider a block of $K$ consecutive base-four positions where the smaller summand has word $H\bmod S$ for an admissible $H$, and the larger summand has a word in $D_{\rm big}(K)$. The sum in these positions must have at least one bit of the smaller kind. Indeed the incoming carry $\kappa$ lies in $\{0,1\}$. If the sum word also belonged to $D_{\rm big}(K)$, subtracting the larger word modulo $S$ would give $H+\kappa\bmod S\in\mathcal D$, contradicting the first tag restriction.

## 5. Distant indices, $4^{j-i}>m_j$

**5.1. Fixing the large coefficient.** Write $P_jg$ for the high part of the larger summand. The smaller summand has value $x<4C4^i<4CP_jm_j$, since $4^j=P_jm_j^2$. The larger summand's low word is less than $P_j$, so $P_jg$ lies in an interval of length at most $(4Cm_j+1)P_j$. Its step is $P_j(m_j\pm1)$, leaving at most $8C+2$ possibilities for $g$.

**5.2–5.4. Recovering the index from the sum.** Fix $g$ and set $W=n-P_jg$, the sum of $x$ and the larger summand's low word. If $C4^i\ge P_j$, then $x\ge P_j$ and $x\le W<2x$. The interval $(W/2,W]$ for $x$ meets at most two block intervals.

Choose $c_0=60$, so $4C\le4^{c_0}$ and $K\le c_0$. Among $i$ with $C4^i<P_j$, at most $c_0+1$ have $i+c_0+1\ge e_j$, as $i<e_j$. For each remaining $i$, $x<4^{i+c_0}\le P_j/4$. The larger low word is at most $2(P_j-1)/3$, so $W<P_j$ and $W=n\bmod P_j$.

The word of $x$ in positions $i,\ldots,i+K-1$ is $H\bmod S$, since $4^i=P_i m_i^2$, the trailing word is less than $P_i$, and $H$ is the retained tag for the high part. The corresponding positions of the larger summand are in its low word. By §4.4 the sum has a bit of the smaller kind somewhere in this range. At position $i+c_0$, the digit of $x$ is zero, the other digit is at most 2, and the incoming carry is at most 1. Thus there is no outgoing carry, and in higher positions below $e_j$ the sum has bits only of the larger kind. Let $\ell$ be the highest base-four position in $n\bmod P_j=W$ containing a bit of the smaller kind. Such a position exists for this case, and $i\le\ell\le i+c_0$. This gives at most $c_0+1$ further choices for $i$, or at most $125$ in all for each $g$.

**5.5–5.7. Recovering the parameters.** For fixed $i,g$, §4.3 gives
$$
 \lfloor W/P_i\rfloor=Cm_i^2+(m_i\pm1)t+h .
$$
Thus $h$ lies in one residue class modulo $m_i\pm1$, in an interval of length at most $(2Cm_i-1)(m_i+1)$. It meets at most $3C+2$ aligned intervals of length $m_i^2$. Within one such interval the high bits of $h$ are fixed. Write its low $2w_i$ bits as $h_0+m_i h_1$, with two $w_i$-bit words. Each can use bits only of its prescribed parity, and these parities are complementary because $w_i$ is odd.

Modulo $m_i-1$ the low part is congruent to $h_0+h_1$. This is a carry-free sum in $[0,m_i-1]$ that determines both words, giving at most two possibilities in any residue class. Modulo $m_i+1$ it is congruent to $h_0-h_1$. If $M_1$ is the mask of all allowed positions for $h_1$, this difference equals $h_0+(M_1-h_1)-M_1$. The first two terms have disjoint bits and sum to a value in $[0,m_i-1]$, so each residue has at most one preimage. If $e_j-e_i<w_i$, then $h<m_i^2$ and zero-padding the missing bits preserves both bounds. Consequently there are at most $6C+4$ values of $h$ overall. Each determines $t$, and §4.3 determines the remaining digits. This completes the uniform count for distant indices.

## 6. Nearby indices, $4^{j-i}\le m_j$

Now $d\le w_j/2$. If the interval $(i,j]$ contained two or more jumps, it would contain both $(w_j-2)^2$ and $w_j^2$, whose separation $4w_j-4$ exceeds $w_j/2$. Thus $f=w_j-w_i$ is 0 or 2. With the exception counted in §4.2 removed, $L=e_j-e_i=d-f\ge0$.

### 6.1. A fixed pair of indices

**1. Parameters.** Let $m=m_i$, and take $\gamma=1$ for a smaller summand of kind $B$, $\gamma=-1$ for kind $A$. The smaller stride is $m+\gamma$, the larger stride $Zm-\gamma$, where $Z=2^f\in\{1,4\}$ and $m_j=Zm$. Put $Q=4^L=P_j/P_i$ and $D=m/Q$. Since $Q=4^{d-f}\le m_j/4^f\le m$, $D$ is a positive integer (all quantities are powers of two).

**2. Residues.** Set
$$
 R=n\bmod P_j,\quad R_L=\lfloor Q R/P_j\rfloor,\quad
 \rho=(\lfloor n/P_j\rfloor-Cm_j^2)\bmod(Zm-\gamma),\quad
 \rho_Z=(Z\rho)\bmod(Zm-\gamma).
$$
In particular $\rho_Z$ is fixed by $n,j,\gamma,Z$, since $Zm=m_j$.

**3. Carry.** Write the smaller parameter $t=Q\tau+\lambda$ with $0\le\lambda<Q$. Removing the common low digits in units of $P_i$ gives
$$
\lfloor n/P_i\rfloor=Q\big(Cm_j^2+(Zm-\gamma)t_{\rm big}\big)
+Cm^2+(m+\gamma)t+h,
\qquad h\in D_{\rm big}(L).
$$
Here $R_L=\lfloor R/P_i\rfloor$. First reducing modulo $Q$, and then dividing by $Q$ and reducing modulo the larger stride, gives
$$
 \gamma\lambda+h=R_L+\epsilon Q,\qquad
 \rho\equiv CmD+(m+\gamma)\tau+D\lambda+\epsilon\pmod{Zm-\gamma}.
$$
The signed carry $\epsilon$ belongs to $\{-1,0,1\}$, since $-Q<\gamma\lambda+h<2Q$.

**4. Counting equation.** Multiplying the congruence by $Z$ and using $Zm\equiv\gamma\bmod(Zm-\gamma)$ gives an integer $k$ satisfying
$$
 C\gamma D+(Z+1)\gamma\tau+ZD\lambda+Z\epsilon
 =\rho_Z+k(Zm-\gamma). \tag{1}
$$
Here $0\le\tau<2CD,\ D\lambda<m,\ 0\le\rho_Z<Zm-\gamma$. For example, after subtracting $\rho_Z$ the absolute value of the left side is bounded by $11Cm+8m+5$, and $Zm-\gamma\ge m-1$. Thus $|k|\le50C$.

**5. Number of representations.** For fixed $k$, the possible $\lambda$ in (1) belong to an interval of length at most $2C(Z+1)/Z+2/D\le4C+2$. Indeed only $\tau$ and $\epsilon$ remain variable after $ZD\lambda$ is isolated. For each $\lambda,\epsilon,k$, (1) gives at most one $\tau$. The carry equation then gives $h$, the original sum gives $t_{\rm big}$, and §4.3 recovers the low words. The bound for a fixed $i,j$ and orientation is therefore $3(100C+1)(4C+3)$.

### 6.2. How many smaller indices can occur?

**6–7. Prefixes and signed offset.** Fix $n,j,\gamma,Z$ throughout this comparison. In particular $m=m_j/Z$ and the larger digit kind are fixed. Write
$$
 \rho_Z=ZD T_L+U_L,\quad 0\le U_L<ZD,\quad
 T_L=\lfloor Q\rho_Z/m_j\rfloor,\quad X_L=R_L-\gamma T_L .
$$
For a particular representation let $J_L=\lambda-T_L-kQ$ and denote its signed offset by $\Delta_L=-\gamma J_L$. Different representations of one length may give different offsets. The carry equation yields
$$
 h\equiv X_L+\Delta_L\pmod Q . \tag{2}
$$
Substituting $\rho_Z=ZD T_L+U_L$ in (1) and using $m=DQ$ yields
$$
 J_L=-\gamma C/Z-(1+1/Z)\gamma\tau/D
       +(U_L-Z\epsilon-\gamma k)/(ZD).
$$

**8. Exceptional lengths.** For fixed $j,Z$, each $L$ specifies the index $i=j-f-L$. At most $K$ lengths have $L<K$. At most 61 lengths have $1\le D<100C$ because, for fixed $m$, $D=m/4^L$ falls by a factor of four at each consecutive length and $100C<4^{60}$. For every length compared below, including the longer one, assume $L\ge K,\ D\ge100C$.

**9. Approximation by the tag.** The smaller summand has retained tag $H=\lfloor(Cm^2+(m+\gamma)t)/m^2\rfloor$. Since $t/m=\tau/D+\lambda/m,\ 0\le\lambda/m<1/D,\ t/m^2<2C/m<1$, accounting for the floor gives $|H-(C+\tau/D)|<3$. Multiplying the preceding expression for $J_L$ by $-\gamma$ gives
$$
 \Delta_L=C/Z+(1+1/Z)\tau/D
              +(-\gamma U_L+\gamma Z\epsilon+k)/(ZD).
$$
The final fraction has absolute value less than $1+1/D+50C/(ZD)<2$, and the other two terms equal $(1+1/Z)(C+\tau/D)-C$. As $\tau/D<2C$, we obtain
$$
 |\Delta_L-((Z+1)H/Z-C)|<8,\qquad |\Delta_L|<10C . \tag{3}
$$

**10. Truncating the longer word.** Suppose two distinct remaining lengths $L_1<L_2$ each have a representation, choosing one for each. Write $s=L_2-L_1,\ M=4^s$. The floors defining $R_L,T_L$ use fixed real numbers $R/P_j,\rho_Z/m_j$, hence
$$
 R_{L_2}=M R_{L_1}+r,\qquad T_{L_2}=M T_{L_1}+u,\qquad 0\le r,u<M.
$$
If $M>20C$, the longer offset satisfies $|\Delta_{L_2}|<M/2$ by (3). Therefore the integer
$$
 \kappa=\left\lfloor(r-\gamma u+\Delta_{L_2})/M\right\rfloor
$$
lies in $[-2,2]$. Equation (2) at the longer length says that the longer word is congruent to $MX_{L_1}+r-\gamma u+\Delta_{L_2}$ modulo $M4^{L_1}$. Taking its upper $L_1$ digits yields
$$
 (X_{L_1}+\kappa)\bmod4^{L_1}\in D_{\rm big}(L_1).
$$
For either sign of the expression, changing the dividend by a multiple of $M4^{L_1}$ changes the quotient after floor division by $M$ by a multiple of $4^{L_1}$. The membership holds because upper digits of a word of the larger kind stay in the same digit set.

**11. Contradiction.** Equation (2) at the shorter length gives $(X_{L_1}+\Delta_{L_1})\bmod4^{L_1}\in D_{\rm big}(L_1)$. Take the bottom $K$ digits of each of the two words and subtract modulo $S$. Since $L_1\ge K$, this gives $(\Delta_{L_1}-\kappa)\bmod S\in\mathcal D$. But (3) for the shorter representation and $|\kappa|\le2$ imply
$$
 \Delta_{L_1}-\kappa=\lfloor(Z+1)H/Z\rfloor-C+\eta,\qquad
 \eta\in\mathbb Z,\quad |\eta|\le12.
$$
Indeed replacing the real $(Z+1)H/Z$ by its floor changes it by less than 1. This contradicts the second admissibility restriction for this $H$.

**12. Counting lengths.** Hence $4^{L_2-L_1}\le20C$ for any two remaining lengths for fixed $n,j,\gamma,Z$. They lie in an interval of width at most $\lceil\log_4(20C)\rceil$, independently of $n,j$. As $20C<4^{60}$, there are at most 61 such integer lengths. Adding the exceptions from step 8 and allowing both values of $Z$ gives at most $2(48+61+61)<400$ indices $i$. Combining this with §6.1 completes the uniform bound for nearby indices.

## 7. Total bound and the all-integers convention

There are at most two larger indices and two orientations. Adding the bounds of §§4.2, 5 and 6 gives
$$
 r_{A,B}(n)\ \le\
 4\left[10C+(8C+2)\,125\,(6C+4)
          +400\cdot3(100C+1)(4C+3)\right]<10^7C^2
$$
for the chosen $C=80000\cdot4^{48}$. Sections 2 and 3 prove the other two assertions of the theorem.

For the version with $A+B=\mathbb N_0=\{0,1,\ldots\}$, take the integer block boundary $N_0=C4^{i_0+1}$, above the coverage threshold in §3.7. Adjoin $\{0,\ldots,N_0-1\}$ to each set. Before this change the two sets have equally many terms below $N_0$, since each consists there of its complete first block and these blocks have equal size. The numbers of newly adjoined elements are thus equal. The increasing enumerations beyond $N_0$ undergo the same finite rank shift, preserving their ratio limit. Every $n<N_0$ is now $0+n$, and coverage above $N_0$ was already proved. Each new element in either coordinate creates at most one ordered pair for fixed $n$, so the increase is at most $2N_0$. Translating just the second modified set by $1$ gives exact coverage of ${1,2,ldots}$ with $0$ allowed in the first set. Translating both modified sets by $1$ gives positive sets covering every integer $nge2$, the smallest possible sum of two strictly positive integers. These translations preserve the ratio limit as both enumerations tend to infinity.

## Machine verification accompanying this revision

The Lean development proves the nearby-block multiplicity estimate starting from both summands' digit expansions. For fixed larger-block data, orientation and ratio, the bound is $168(100C+1)\cdot3\cdot4C$. The exceptional adjacent jump of §4.2 is treated separately in the manuscript. Additional Lean lemmas verify the interval lemma, the simultaneous admissibility of four tags for the actual stride formulas and digit masks, digit recovery, detection of the distant tag, and the odd-width folding argument. The global existence theorem and the assembly of its three conclusions remain to be formalized. The accompanying [verification notes](verification/README.md) identify the statements, hypotheses and commands.
