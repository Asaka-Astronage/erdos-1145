# A bilinear variance inequality for bounded mixed representation counts

Use the Abel parameter $x=e^{-2t}$ and the logarithmic average $L_T$ as in [the notation](derivation.md). Fix a finite set $E$ of shifts. For this theorem only set $m_e(t)=\sqrt{2t}\sum_{a\in A\cap(B-e)} e^{-2ta}$ and $m_{T,e}=L_Tm_e$. The proof uses the Bessel lower bound, the positive covariance blocks and the order-two jet bounds. No rank-displacement assumption is needed.
#### 定理 A（1 行初等・普遍双線形 Hesse 不等式：順位差仮定も SDP も不要）【証明済み＋有理検算済み】

**定理 A（普遍双線形分散改善）**
$A, B \subseteq \mathbb{N}_0$ は十分大きな $n$ で $r_{A,B}(n) \le K$ を満たすとし、$E \subset \mathbb{Z}$ を任意の有限集合、$M_T^2 = \sum_{e \in E} m_{T,e}^2$、$V_T = L_T(\beta_t - \alpha_t^2)$、$\Lambda_T := L_T(\alpha_t^2) / M_T^2$ とする（$\liminf M_T^2 > 0$ の部分列に沿う）。このとき**順位差の上界を一切仮定せず**、1 階微分 $H(t) = Z_{00} + t Z_{11}$ のみから、任意の $t > 0$ に対し次の厳密恒等式が成り立つ：
$$E_T |Z_{00} + t Z_{11}|^2 = M_T^2 \left[\left(1 + \frac{t}{8} + \frac{9}{256} t^2\right) B_{0,0} - t B_{1,1} - \frac{7}{16} t^2 B_{0,2} + \frac{3}{2} t^2 B_{2,2}\right] + O_K(1/T).$$
ここで $-t B_{1,1} \le 0$ は**奇数モーメントの上界を一切使わずに無料で落ち**、$B_{0,0} \le v_T := V_T / M_T^2$、$B_{2,2} \le \frac{1}{16}(v_T + \Lambda_T) + o(1)$、$|B_{0,2}| \le \sqrt{B_{0,0} B_{2,2}}$ を用いて $t > 0$ を最適化すると、全ての $\Lambda_T \ge 0$ に対し次が成り立つ：
$$\frac{V_T}{M_T^2} \ge 1 + \frac{1}{60 + 40\,\Lambda_T} - o(1) \qquad \left(\text{特に } 1 + \frac{1}{64 + 40\,\Lambda_T} - o(1) > 1\right).$$


For the optimization write $v=V_T/M_T^2$. If $v$ is already above $1+1/(60+40\Lambda)$ the assertion follows directly. Otherwise $v\le61/60+o(1)$. Comparing the lower bound $(1+t/8)^2$ with the jet upper bound above gives $v-1\ge Bt-Qt^2-o(1)$, with $B\ge59/480$ and $Q\le3481/15360+(19/128)\Lambda$ up to vanishing errors. Here the mixed term is bounded by $\sqrt{v(v+\Lambda)}\le v+\Lambda/2$. Maximizing the quadratic gives the required reciprocal because $4(3481/15360)=60(59/480)^2$ and $4(19/128)<40(59/480)^2$. The earlier substitution $v\le65/64$ did not follow from $v\le61/60$. Hesse’s symmetric constant is stronger when $A=B$. [Hesse’s source and paper](https://github.com/azxer-gif/erdos-turan-lower-bound-8)
