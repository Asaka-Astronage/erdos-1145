# 原文との照合

和をちょうど \(n\) とする順序付き個数を \(r_{A,B}(n)\)、\(n\) 以下とする累積個数を \(R_{A,B}(n)\) と書く。文献の \(r\) が後者を指すときもこの記号に直した。以下の「確認範囲」は定理を引用するために読んだ箇所であり、論文全体の査読を意味しない。

## 予想・対数の目盛り・切り出し

- **Erdős–Turán, 1941, *On a Problem of Sidon in Additive Number Theory, and on Some Related Problems*.** §III、特に p.215 の予想 (2) を確認した。十分大きい全 \(n\) で \(f(n)>0\) なら \(\limsup f(n)=\infty\) という命題である。直前の予想 (1) は累積値 \(cn+O(1)\) を問題にしており、別の主張である。順序付き・順序なしはこの発散問題に影響しない。[原論文](https://combinatorica.hu/~p_erdos/1941-01.pdf)
- **Erdős, 1956, *Problems and results in additive number theory*, pp.127–137.** §2、特に (5), (6) を読んだ。独立選択の大数での確率は \(c_1\sqrt{\log n/n}\)。\(c_1>\sqrt{2/\pi}\) として、ほとんどすべての列で、ある正定数 \(c_2,c_3\) によって全大数で \(c_2\log n<f(n)<c_3\log n\) と述べる。固定した対象和で別々の非対角分解が素な頂点対になることが積評価に効く。ここから任意の部分集合の混合表現については何も従わない。[1956 年本文 §2](https://combinatorica.hu/~p_erdos/1956-17.pdf)
- **Erdős, *Some Unsolved Problems*, 数論 §§2–3.** Cambridge の原文を確認した。§2 で ET に続けて、基底ならおそらく \(\limsup f(n)/\log n>0\) と述べる。§3 の \(f(n)/\log n\to C>0\) が可能かという別問題と区別する。従って \(o(\log n)\) 基底の存在は従来の構成の改善であると同時に、明記された強化予想への反例である。確認した公開原著にはこの強化の解決は見当たらない。[Cambridge 出版本文](https://assets.cambridge.org/97805216/07667/excerpt/9780521607667_excerpt.pdf)
- **Erdős–Tetali, 1990, *Representations of integers as the sum of \(k\) terms*.** Random Structures & Algorithms 1, 245–261。出版社公開の著者抄録・書誌・参考文献を確認した。各固定 \(k\ge2\) に対し \(k\) 個の**異なる**元による表現数が全大数で \(\Theta(\log n)\) の漸近基底を与える。\(k=2\) は順序を付けて2倍、重複可で対角を高々1足せばよい。本文の \(k>2\) の依存関係評価は確認していない。[Wiley 公開抄録](https://onlinelibrary.wiley.com/doi/abs/10.1002/rsa.3240010302)
- **Jain–Pham–Sawhney–Zakharov, *An explicit economical additive basis*, オンライン刊行 2025.** 抄録・導入を確認。\(A+A=\mathbb N_0\)、すべての \(\varepsilon>0\) で \(r_{A,A}(N)=o(N^\varepsilon)\) となる**明示的**集合を与える。導入で Erdős の確率と対数上界、ET の未解決性を説明する。この明示的な上界は \(o(\log N)\) を含意しない。[Cambridge 出版本文](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/an-explicit-economical-additive-basis/F749896F8A541F7CF51238D198C9B064)
- **Larsen, arXiv:2603.03472, *Three Questions of Erdős–Nathanson on Asymptotic Bases of Order 2*.** 導入・Theorem 1 を確認。表現数の発散、互いに素な二つの自己和基底への分解、極小基底の包含の三性質について八通りの組合せを与える。著者の記号で十分大きい \(C\) に対する \(r_A(n)>C\log n\) から後二者が従う古い定理も説明する。自己和で基底となる部分集合を取ることと、その二集合の**混合和**を一様有界にすることは異なる要求である。[arXiv 本文](https://arxiv.org/pdf/2603.03472)
- **Saxton–Thomason, *Hypergraph containers*, arXiv:1204.6595v3.** Definitions 3.1–3.2、Corollary 3.6(a)–(c) を原文で照合した。固定一様度 \(r\)、\(0<\epsilon,\tau<1/2\)、\(\delta(H,\tau)\le\epsilon/(12r!)\) の下で、すべての独立集合を覆い、各誘導辺数が全辺数の \(\epsilon\) 倍以下、族の対数濃度が \(O_r(v\tau\log(1/\tau)\log(1/\epsilon))\) 以下（\(v\) は頂点数）。[TRANSFER 定理3](TRANSFER.md) では左右コピーに同一和の \(K+1\) 個の対を置くハイパーグラフを定義し、共次数から小さい側の濃度・同時確率まで導いた。一般コンテナ定理は既知。ランダム集合中の最大 Sidon 部分集合の研究もあり、ここでの非対称な二部分集合の定式化の優先権は判断していない。[Saxton–Thomason 本文](https://arxiv.org/pdf/1204.6595) · [関連する一集合の研究の範囲を示す Fabian–Rué–Spiegel の抄録](https://arxiv.org/abs/1911.13275)

## 順位距離・混合和・桁による直和

- **Kiss–Sándor, arXiv:1504.07411v2.** 定義、Theorems 3, 5、Lemma 1 とその証明を確認した。\(s_A(x)=\max_{n\le x}\#\{i\le j:a_i+a_j=n\}\)、\(d(x)=\max_{\min(a_i,b_i)\le x}|a_i-b_i|\)。Lemma 1 は
  \[
  \frac{s_A(x-2d(x))}{4d(x)+1}\le s_B(x)\le (4d(x)+1)s_A(x+2d(x)).
  \]
  両端を置き換えるため対象和は \(2d\) ずれる。Theorem 3 は大域的に有限な \(s_A,d\) で可能な三つ組を記述し、Theorem 5 では \(s_A,s_B\) を指定しても、発散する任意の単調関数 \(f\) で順位 \(i\) の差を \(f(i)\) 以下にする例がある。混合和の余有限性は課さない。今回の片端の単射はこの比較原理の直接の変形である。[原文 pp.1–5](https://arxiv.org/pdf/1504.07411)
- **Benevides ほか, *Additive properties of a pair of sequences*（Acta Arith. 139, 2009）.** 公開本文 §2、Theorem 5、Construction 7、Theorem 8 を確認した。co-Sidon は混合和が一意な対。有限区間での小さい側の個数を抑え、4進の相補的な二桁集合で二つの無限列による一意被覆を示す。一集合の無限 Sidon 列には \(\liminf S(x)/\sqrt{x/\log x}\le c\) という古典的制約を引用する。[NECESSARY §4](NECESSARY.md) の同色ごとの区間・差の計数はこの系統。順位付き混合問題に用いた多色の不等式 (11) はそこで直接引用した定理ではない。[出版 PDF §2](https://www.impan.pl/shop/en/publication/transaction/download/product/82235)
- **Nathanson, *Additive systems and a theorem of de Bruijn*, arXiv:1301.6208.** contraction の定義（Lemma 2）、Theorems 2–3 を確認。非負整数すべてを一意に表す加法系は混合基数の桁系またはその桁を分割してまとめた系である。[CLASSES §1](CLASSES.md) の比に関する系はこの既知の分類に桁の空白の計算を足したもの。有限個の欠損を許す系全体にこの分類を適用していない。[原文](https://arxiv.org/pdf/1301.6208)
- **Howe–Huffman–Kohlmeyer–Kruer, *Balanced additive complements with bounded representation functions*, hexagon:2611.00758v1.** 指定の手元 PDF で Theorem 1.1、Lemma 2.1、§4 の持ち上げ、§6 の順位比較を確認した。正整数の二列で \(|a_i-b_i|\le5\sqrt{b_i}\)、\(n\ge16384\) を全被覆、全整数で \(r_{A,B}(n)\le47005\)。平方根の引数は \(b_i\)。片側の \(g_A(x)\) では \(5\sqrt x+O(1)\) を与える。旧点の剰余占有、危険な子の個数を抑える方法、対応から順位に直す方法が PAPER の出発点である。ここでの段別の実距離下界は PAPER のアンカー公式を使う。指定された原文 PDF

## 文法・自動集合・密度法

- **GitHub issue #379 とコミット 2c9a8e06、2026-11-24.** issue 本文・著者コメントと初回の証明差分を全行読んだ。固定した任意の基数・固定有限 fanout・線形 MCFG・標準展開を仮定する。非多項式語数なら、ある \(\delta,c>0\) で全大数 \(x\) に \(\max_{n\le x}r_A(n)\ge cx^\delta\)、また無限個の \(n\) で \(r_A(n)\ge c n^\delta\)。著者は順序なし（対角あり）。削除規則の射影正規化、再帰文脈の変数配置と \(2d\) 個の隙間、位置値での相補選択、同型文脈のない場合の最深出現帰納を [CLASSES §2](CLASSES.md) で再構成した。文法の多義性・変数の置換・同一出力への併合はこの証明を壊さない。査読・Lean 検証を確認した結果ではない。後続 5f61915c は長さごとに文法を変更する場合のサイズ下界を扱う別稿であり、主張と設定のみを読み、今回の証明には使っていない。[issue](https://github.com/1337isnot1337/solved-conjectures/issues/379) · [固定文法の証明](https://github.com/1337isnot1337/solved-conjectures/commit/2c9a8e068fd0e965e0adfad042cf2018c30efcf4) · [後続コミット](https://github.com/1337isnot1337/solved-conjectures/commit/5f61915c)
- **Bell–Hare–Shallit, arXiv:1710.08353.** 導入の基底・疎性の定義、Theorems 1.1–1.2、§2 の語数の設定を確認。\(k\)-自動集合 \(S\) が、すべての十分大きい整数を一様有限個**以下**の元で表せるための必要十分条件は、非疎（計数が対数の冪で抑えられない）かつ \(\gcd(S)=1\)。可判定で、最小項数上限と対応する最小開始点も計算できる。二項和の有界性を分類する定理ではない。[原文](https://arxiv.org/pdf/1710.08353)
- **Li–Zhang, arXiv:2605.30922v1.** 原文 Theorems 1–3 と §2 の設定を読んだ。\(E=\mathbb N\setminus(A+A)\) の上自然密度 \(D(E)<7/32\) なら順序付き \(\limsup r_A>5\)、\(D(E)<1/2\) なら \(>3\)。レベル4の**下 Abel 密度**が \(1/16+3D(E)\) より大きければ \(>7\)。奇数レベルが対角に支えられることを使う。対にこの奇偶性はない。移し替えによって \(C\) に適用しても固定の下限しか得られず、任意の \(K\) との矛盾には至らない。[原文](https://arxiv.org/html/2605.30922v1)

## 二列の Erdős–Fuchs 型定理

いずれも \(c>0\)。\(r_{A,B}(n)\) の最大値と、以下の \(R_{A,B}(N)-cN\) の大きさを取り違えないことが今回の応用に重要である。

|原著・確認範囲|今回に関係する主張と読み方|
|---|---|
|Sárközy, *On a theorem of Erdös and Fuchs*, Acta Arith. 37 (1980), 333–338。出版社の書誌を確認。出版社が案内する PDF は配信先で HTTP 403、1980 年本文は直接確認できなかった。|二列の同順位差が \(o(\sqrt{a_i}/\log a_i)\) なら \(R_{A,B}(N)=cN+o(N^{1/4}/\sqrt{\log N})\) は不可能。正確な小さい \(o\) と両対数指数は Horváth 2002 p.321 の (1), (2) および Dai–Pan の導入で照合した。[出版社](https://doi.org/10.4064/aa-37-1-333-338) · [Horváth の再掲](https://www.impan.pl/shop/publication/transaction/download/product/83802)|
|Horváth, *On a theorem of Erdős and Fuchs*, Acta Arith. 103 (2002), 321–328。本文 pp.321–323 の定理、母関数と積分の設定を確認。|重複を許す非減少非負列 \(A^{(1)},\ldots,A^{(k)}\) について、最初の二列の順位差が \(o(\sqrt{a_i^{(1)}}/(\log a_i^{(1)})^{k/2})\)、\(j\ge3\) の計数が第1列と両側定数倍で比較可能なら、累積 \(k\) 項表現数の余り \(o(N^{1/4}(\log N)^{1-3k/4})\) を排除。\(k=2\) では追加の列数条件は空で、1980 年と同じ指数になる。[出版 PDF](https://www.impan.pl/shop/publication/transaction/download/product/83802)|
|Horváth, *An improvement of an extension of a theorem of Erdős and Fuchs*, Acta Math. Hungar. 104 (2004), 27–37。出版社公開の著者抄録を確認。本文は購読対象。|集合の場合の十分条件は \(\lvert a_i-b_i\rvert =o(\sqrt{a_i})\) と \(\lvert A(N)-B(N)\rvert =O(1)\) の併用。排除する余りは \(o(N^{1/4})\)。微分法の使用は原抄録にあり、数式の条件と結論は Dai–Pan p.2 の (H1), (H2), (1.5) で照合。2004 年原証明を読めた範囲には数えない。[出版社](https://link.springer.com/article/10.1023/B%3AAMHU.0000034360.41926.5a) · [Dai–Pan による記述](https://arxiv.org/pdf/1608.08433)|
|Dai–Pan, *On the Erdős–Fuchs theorem*, arXiv:1608.08433v1。導入、Theorem 1.1、Lemma 2.1 と交差区間による計数を確認。|任意の \(0\le\alpha\le1/4\)、\(\lvert a_i-b_i\rvert =o(a_i^{1/2-\alpha})\)、\(\lvert A(N)-B(N)\rvert =O(N^\alpha)\) の下で \(R_{A,B}(N)=cN+o(N^{1/4})\) は不可能。\(\alpha=0\) が上の Horváth 型。今回、有界な混合多重度から計数差を \(\ll_K\sqrt{d(N)+1}\) と抑え、\(\alpha=1/6\) を代入した。論文自体の定理とこの代入を区別する。[原文](https://arxiv.org/pdf/1608.08433)|

## 手元の資料と検証の範囲

- **PAPER と主任のメモ。** 日本語版 §§1–6 と監査メモを読み、特に §3 の同段被覆が採用後の剰余全体を通る点、§§2, 6 の予算と §5 の順位整列を下界の入力として照合した。本稿の下界は実点の位置・剰余とその被覆部分だけで証明でき、\(10^{28}\) の全場合分けの再認証を必要としない。PAPER の主定理を失効させる誤りは今回の確認では見つからなかった。§6 の独立検査範囲についての主任の留保はそのまま残る。構成 · 主任の通読
- **二自動集合の手元稿。** 証明 §§2–3 を確認。各々が整数基数（同一でなくてよい）で自動、\(a_i/b_i\to1\)、\(A+B\) 余有限なら混合表現にべきの山。従属基数を共通基数に直し、独立基数では空白と無理回転から正の下密度を得る。一集合の正規言語の場合について、手元稿自身が Albayrak の先行を挙げている。今回その学位論文原文は再検証していない。手元の証明
- **並行する指数側の作業。** 別予定を扱う途中稿の冒頭と点生成式を参考に見た。そこに掲げられた改善指数を検証済みの定理として使用していない。CLASSES の二つの具体的下界の対象は上記の完成済み PAPER の各予定に限定される。並行作業フォルダ
