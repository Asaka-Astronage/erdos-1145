# 二集合の対数平均と有理数証明書

この節の定理 B では $e_i=b_i-a_i$ と $A_e=\{a_i:e_i=e\}$ を使う。前版の $A\cap(B-e)$ は他順位の一致も拾うため、二つの系の集中度を与えない。例えば $A=(0,1,4),B=(1,2,4)$ では $A_0=\{4\}$ だが $A\cap B=\{1,4\}$。$A_e\subseteq A\cap(B-e)$ により Bessel の下界は順位別の質量に弱めても成り立つ。以下の全ての $M_T^2$ と $S_{2,T}$ はこの順位別の量を表す。全交差で成り立つ別の分散評価については[定理 A](variance.md)を参照。

#### 設定と基本構造（二集合の混合和）

$A, B \subseteq \mathbb{N}_0$ を無限集合とし、混合表現数 $r_{A,B}(n) = \#\{(a,b) \in A \times B : a + b = n\}$ が十分大きな $n$ で $r_{A,B}(n) \le K$ を満たすとする。$x = e^{-2t}$、$\sigma = 1 - x$、$f_A(z) = \sum_{a \in A} z^a$、$f_B(z) = \sum_{b \in B} z^b$、
$$\alpha_t = \sigma f_A(x) f_B(x), \qquad b_t = \sigma f_A(-x) f_B(-x), \qquad \beta_t = \sigma \sum_{n \ge 0} r_{A,B}(n)^2 x^n$$
とする。Hesse §2 と同一の滑らかな二弧切断 $q_t(\theta) = \chi_t(\theta)\chi_t(\theta-\pi)$（$|\theta|, |\theta-\pi| \le \sqrt{t}$ で $0$、$t^{1/4}$ の外で $1$）と対数平均 $L_T h = \frac{1}{T}\int_T^{2T} h(e^{-u})\,du$、$E_T H = \frac{1}{T}\int_T^{2T}\int_{-\pi}^{\pi} q_{e^{-u}}(\theta) H(e^{-u},\theta)\,\frac{d\theta}{2\pi}\,du$ を用いる。

正規化解析関数
$$X_t(w,\theta) = (2t)^{1/4} f_A(e^{-tw+i\theta}), \qquad \tilde{X}_t(w,\theta) = (2t)^{1/4} f_B(e^{-tw+i\theta})$$
に対し、Hesse §3 と同じ Laguerre 多項式 $L_i(s)$（重み $s^{-1/2} e^{-2s}$ に関する直交モニック多項式、$\gamma_i = \frac{(2i)!}{16^i}$、特に $L_0(s) = 1$, $L_1(s) = s - \frac{1}{4}$, $\gamma_0 = 1$, $\gamma_1 = \frac{1}{8}$）と微分作用素 $D = -\partial_w$ を用いて
$$Y_i^{(A)}(\theta) = (L_i(D) X_t)(1,\theta), \qquad Y_j^{(B)}(\theta) = (L_j(D) \tilde{X}_t)(1,\theta), \qquad Z_{ij}(\theta) = Y_i^{(A)}(\theta)\overline{Y_j^{(B)}(\theta)}$$
を定義する。

#### 三つの補題

1. **多ずれ同時 Bessel 下界（補題 1.2）**：順位差に現れるずれを含む有限集合 $E \subset \mathbb{Z}$ と各 $e \in E$ に対する重み $m_e(t) := (2t)^{1/2}\sum_{a \in A_e} e^{-2ta}$、$m_{T,e} := L_T(m_e(t))$、$M_T^2 := \sum_{e \in E} m_{T,e}^2$ を置く。任意の線形結合 $H = \sum_{i,j} \alpha_{ij} Z_{ij}$ に対し、$0 \le q_t \le 1$ より $q_t^2 \le q_t$、したがって周波数 $-e$（$e \in E$）での Bessel 不等式と $u \in [T, 2T]$ の Cauchy–Schwarz、さらに $L_j(t(a+e)) = L_j(ta) + O_{j,e}(t(1+(ta)^{j-1}))$ と $1 - q_t$ の除外誤差 $O_{i,j}(t^{1/8})$ より
   $$E_T |H|^2 \ge \left(\sum_i \alpha_{ii}\gamma_i\right)^2 M_T^2 - O_{\alpha,E,K}(1/T).$$
   また $C_T^{\mathrm{bi}} := E_T |Z_{00}|^2 \le L_T(\beta_t - \alpha_t^2 - b_t^2) + O_K(e^{-T/4}) \le V_T + o(1)$（ここで $V_T := L_T(\beta_t - \alpha_t^2)$）。

2. **$(S, U)$ Bochner 分解と偶奇ブロック分離（補題 1.3）**：$Z_{ij}\overline{Z_{kl}} = (Y_i^{(A)} Y_l^{(B)})\overline{(Y_k^{(A)} Y_j^{(B)})}$ と書き換えると、積 $Y_i^{(A)} Y_l^{(B)}$ は和微分 $S = D_A + D_B$ と差微分 $U = D_A - D_B$ の多項式として展開できる。Hesse §3 の部分積分漸化式を $S$ 方向に適用すると
   $$E_T\!\left[(S^a U^p (X_t \tilde{X}_t))\,\overline{(S^b U^q (X_t \tilde{X}_t))}\right] = \frac{(p+q+a+b)!}{2^{a+b}} M_T^2 B_{p,q} + O(1/T)$$
   となる。ここで $(A, B) \leftrightarrow (B, A)$ の対称化（$U \mapsto -U$、$\sum_{i,j} \alpha_{ij} Z_{ij} \mapsto \sum_{i,j} \alpha_{ji} \overline{Z_{ij}}$）を行うと $B_{p,q} = 0$（$p+q$ 奇数）が強制され、Bochner の定理により行列 $B$ は**偶ブロック $B^{\mathrm{even}} = (B_{2r,2s}) \succeq 0$ と奇ブロック $B^{\mathrm{odd}} = (B_{2r+1,2s+1}) \succeq 0$ に直和分解**される（一集合 $A=B$ では $U^{2r+1}(X_t^2) \equiv 0$ のため $B^{\mathrm{odd}} \equiv 0$ に潰れていたのが、二集合では $B^{\mathrm{odd}} \succeq 0$ が非自明に生き残る）。

3. **非負性からの 3 行 Fubini 対角上界（補題 1.4）**：$a, b \ge 0$ より $|a - b| \le a + b = n$。$q_t \le 1$ を外して Parseval と Fubini（$\int_0^\infty 2 s^{2p} e^{-2s}\,ds = (2p)!/4^p$）を適用すると：
   - **（普遍上界：順位差仮定なし、全 $p \ge 1$）**
     $$M_T^2 B_{p,p} \le \frac{1}{4^p} L_T(\beta_t) + O_{p,K}(1/T) = \frac{1}{4^p}\bigl(V_T + L_T(\alpha_t^2)\bigr) + O_{p,K}(1/T).$$
   - **（有界順位差の奇数キャンセル：$|b_i - a_i| \le d$、全奇数 $p \ge 1$）** $b_i = a_i + e_i$（$|e_i| \le d$）と書く。同色対 $e_i = e_j$ の組 $(a_i, b_j)$ と $(a_j, b_i)$ は同じ和 $n = a_i + a_j + e_i$ を与え、$p$ が奇数のため $(a_i - b_j)^p + (a_j - b_i)^p = (a_i - a_j - e_i)^p - (a_i - a_j + e_i)^p = O_{p,d}(n^{p-1})$ と主項が相殺する。したがって異色表現数 $r_{\mathrm{diff}}(n) := \#\{(i,j) : a_i + b_j = n,\, e_i \neq e_j\}$ のみが残り、
     $$M_T^2 B_{p,p} \le \frac{1}{4^p} L_T\!\left(\mathbb{E}_t[r_{\mathrm{diff}}^2]\right) + O_{p,d,K}(1/T) \qquad (\text{全奇数 } p \ge 1).$$
     さらに $0 \le r_{\mathrm{diff}} \le r_{A,B} \le K$（有限例外除く）より $\mathbb{E}_t[r_{\mathrm{diff}}^2] \le K\,\mathbb{E}_t[r_{\mathrm{diff}}] + o(1) = K(\alpha_t - \sum_e m_e(t)^2) + o(1)$。

---

#### 定理 B（双線形 Hesse Bochner 証明書：$K \le 5$ 改良と $K \le 7$ 二集合摂動安定性）

**構成原理**：次数 $d \in \{2, 3\}$ において Hesse §4.1–4.2 と同様に最高対角 $(d, d)$ を基底から除き、対称基底の $J = \{(j, d)+(d, j) : 0 \le j < d\}$ と反対称基底の $J^- = \{(j, d)-(d, j) : 0 \le j < d\}$ 上の Gram 小行列を**有理数として厳密一致**させる（$W_{\mathrm{anti}}|_{J,J} = W_{\mathrm{sym}}|_{J,J}$）。これにより最高偶次数 $p = 2d$ の項が恒等的に零となり、任意の有理行列証明書 $(W_{\mathrm{sym}}, W_{\mathrm{anti}}, c_0, \lambda)$ で $c_0 E_{00} - M_{\mathrm{even}} \succeq 0$ かつ $\mathrm{diag}(\lambda) - M_{\mathrm{odd}} \succeq 0$ を満たすものは、有界順位差 $|b_i - a_i| \le d_0$ を持つ二集合対 $(A, B)$ に対し、前節の解析的補題とその誤差評価により次を与える：
$$C_T^{\mathrm{bi}} \ge B_{\mathrm{eff}} M_T^2 - O_{\mathrm{eff}} L_T\!\left(\mathbb{E}_t[r_{\mathrm{diff}}^2]\right) - O_{d_0,K}(1/T).$$

**純有理検算済み証明書一覧**（`bilinear_certs.json` に全有理係数を保存、独立純有理検算器 `verify_k7_exact.py` で5件を確認）：

| 証明書名 | 次数・行数（sym+anti） | 評価点 $R_{\mathrm{test}}$ | 厳密下界 $\kappa(R_{\mathrm{test}})$ | $B_{\mathrm{eff}}$ | $O_{\mathrm{eff}}$ | 検証状態 |
|---|---|---|---|---|---|---|
| `K5_deg2` | deg 2（3+3 行） | $1.03$ | $\ge 1.02919146$ | $1.04015931$ | $0.01064840$ | **純有理検算 PASS** |
| `K5_deg3` | deg 3（5+6 行） | $1.03$ | $\ge 1.02962049$ | $1.04260893$ | $0.01261013$ | **純有理検算 PASS** |
| `K7_deg2` | deg 2（**2+2 行**） | $0.01$ | $\ge 1.07866350$ | $1.08592127$ | $0.72577697$ | **純有理検算 PASS** |
| `R8_deg2` | deg 2（3+3 行） | $8.00$ | $\ge 1.01219895$ | $1.01785947$ | $0.00070757$ | **純有理検算 PASS** |
| `R8_deg3` | deg 3（6+7 行） | $8.00$ | $\ge 1.01117749$ | $1.01806244$ | $0.00086062$ | **純有理検算 PASS** |

**順位別質量に関する二つの系（被覆と有界順位差の下）（対数ずれ集中度 $S_{2,T} := M_T^2 / L_T(\alpha_t)$ に対する厳密上界）**：
$A, B \subseteq \mathbb{N}_0$ は有界順位差 $|b_i - a_i| \le d_0$ を持ち、十分大きな $n$ で $1 \le r_{A,B}(n) \le K$ とする（$\alpha_t$ や色比率 $f_e/f_A$ の収束は仮定しない；収束する場合は $S_{2,T} \to S_2 = \sum_e p_e^2$）。

1. **系 B1（$K \le 5$ の厳密改良）**
   $1 \le j \le 5$ で $(j-2)(j-4) \le 3\cdot\mathbf{1}_{j\text{ odd}}$ と $L_T(\mathbb{E}_t[r_{\mathrm{diff}}^2]) \le 5(L_T(\alpha_t) - L_T(\sum_e m_e^2)) + o(1)$、さらに Cauchy–Schwarz $L_T(\sum_e m_e^2) \ge M_T^2$ と Jensen $L_T(\alpha_t^2) \ge \bar{\alpha}_T^2$（$\bar{\alpha}_T = L_T(\alpha_t)$）を `K5_deg3` 証明書と結合すると、両辺の係数がすべて正号で噛み合い、
   $$(3 + B_{\mathrm{eff}} + 5 O_{\mathrm{eff}}) M_T^2 \le (9 + 5 O_{\mathrm{eff}})\bar{\alpha}_T - \bar{\alpha}_T^2 - 8 + o(1)$$
   を得る。$\bar{\alpha}_T + 8/\bar{\alpha}_T \ge 4\sqrt{2}$ より
   $$\limsup_{T \to \infty} S_{2,T} \le \frac{9 - 4\sqrt{2} + 5 O_{\mathrm{eff}}}{3 + B_{\mathrm{eff}} + 5 O_{\mathrm{eff}}} < \mathbf{0.829635} \quad (\text{旧 `PROOF_K.md` 定理 2：} 0.83578644).$$
   特に収束極限では $\max_e p_e \le \mathbf{0.910843}$（旧 $0.914214$）。

2. **系 B2（$K \le 7$ の二集合摂動安定性定理）**
   $1 \le j \le 7$ で $(j-2)(j-6) \le 5\cdot\mathbf{1}_{j\text{ odd}}$ を同様に `K7_deg2`（**わずか 2+2 行**）と結合し、$\bar{\alpha}_T + 12/\bar{\alpha}_T \ge 4\sqrt{3}$ を用いると
   $$\limsup_{T \to \infty} S_{2,T} \le \frac{13 - 4\sqrt{3} + 7 O_{\mathrm{eff}}}{5 + B_{\mathrm{eff}} + 7 O_{\mathrm{eff}}} < \mathbf{0.998736}.$$
   対偶として、**$\limsup_{T\to\infty} S_{2,T} > 0.998736$ならば $\limsup_{n\to\infty} r_{A,B}(n) \ge 8$**。
