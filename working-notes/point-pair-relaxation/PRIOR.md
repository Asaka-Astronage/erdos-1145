# 先行調査　2026-11-29 JST

09:58 開始。文献調査を先に行い、以下を記録してからモデル実験に移った。対象期間は直近60暦日（10月1日から11月29日）。指定の禁止サイトは開いていない。

## 調べた場所と検索語

- 原論文の著者サイト、出版社、arXiv とウェブの論文索引で “bounded representation function additive basis linear programming”, “Erdős–Turán semidefinite / flag algebra / sum of squares”, “Borwein Choi Chu dual certificate”, “Delsarte Sidon semidefinite programming”, “finite additive bases upper bound postage stamps Fourier”, “generalized Sidon sets interval linear programming autoconvolutions” を検索。引用から Kim–Pilanci と Grekos ほかまで逆引きした。
- 直近分は arXiv・GitHub・Zenodo のドメイン別に、日付フィルタと “Erdős Turán additive bases”, “Sidon”, “autoconvolution”, “dual”, “certificate” を組み合わせた。GitHub の README と履歴、原稿のデータ公開節も照合した。ドメイン検索は網羅的なデータベース抽出ではない。
- GitHub repository search、export.arxiv.org API、Zenodo records API にも期間付きで照会した。ウェブ取得器では API 応答を取得できず、ローカルからの読み取りは DNS 不通。Zenodo の対象レコードと検索 UI にも取得制限があった。0 件とは扱わない。

## 開いた原文と確認事項

| 原文 | 確認した範囲と本件との差 |
|---|---|
| Grekos–Haddad–Helou–Pihko, *On the Erdős–Turán conjecture* (2003), §§6.4–6.5, 6.10 | 0 始まりの自己和で、区間版 r の境界 1,6,13,56,70、全和版 t の境界 1,5,11,46,60。境界は最初の不可能な終点。二種類を両方較正する。[原論文](https://www.sciencedirect.com/science/article/pii/S0022314X03001082)・[著者論文の読めた版](https://www.academia.edu/95519848/On_the_Erd%C5%91s_Tur%C3%A1n_conjecture) |
| Borwein–Choi–Chu, *An old conjecture of Erdős–Turán on additive bases* (2006) | 全被覆の自己和で順序付き上限 7 を排する有限計算。接頭辞を延ばすアルゴリズム。SFU の PDF は本文のテキスト層に文字化けがあり、著者 PDF の検索表示と書誌・結論を照合した。[著者 PDF](https://www.sfu.ca/~schoia/paper/erdos.pdf)・[DOI](https://doi.org/10.1090/S0025-5718-05-01777-1) |
| Nathanson, *Generalized additive bases, König's lemma, and the Erdős–Turán conjecture* | 有限から無限へのコンパクト性。元の論文の表示は非減少順。ここでは順序付きで、被覆開始点を量化する。[原文](https://arxiv.org/abs/math/0302155) |
| Konstantoulas, および Li–Zhang, *An Improvement of Konstantoulas’ Density Constant* | 単一集合の余有限版の較正根拠。欠落の上密度がそれぞれ 1/10、7/32 未満なら順序付き limsup は 5 を超える。静的な有限 LP の列挙値とは別の解析的先行。[Konstantoulas](https://www.impan.pl/shop/en/publication/transaction/download/product/82814)・[Li–Zhang](https://arxiv.org/html/2605.30922v1) |
| Güntürk–Nathanson, *A new upper bound for finite additive bases* | 区間の被覆と、目標区間の右側に流れる表示の数を三角多項式で評価。基底の大きさを固定した被覆長の問題で、点別の多重度上限と二列の順位対応は課さない。[著者 PDF](https://cims.nyu.edu/~gunturk/gunturk_nathanson.pdf) |
| Green, *The number of squares and B_h[g] sets*、Cilleruelo–Ruzsa–Trujillo, *Upper and Lower Bounds for Finite B_h[g] Sequences*、Cilleruelo–Ruzsa–Vinuesa, *Generalized Sidon sets* | 有限区間の濃度上界（または構成）と周波数・畳み込みを照合した。原論文ごとに順序の規約が違う。CRV は巡回群の極値と整数区間の極値を区別する。[Green](https://www.impan.pl/shop/publication/transaction/download/product/82571)・[CRT 書誌](https://www.sciencedirect.com/science/article/pii/S0022314X01927672)・[CRV](https://arxiv.org/pdf/0909.5024) |
| Martin–O'Bryant, *The supremum of autoconvolutions, with applications to additive number theory*、Matolcsi–Vinuesa, *Improved bounds on the supremum of autoconvolutions* | 実直線上の区間台に対して自己畳み込みの最大値を押し上げる。区間台から外れた場所の零、台の倍の幅、区間上での補助三角多項式の下界が使える。MV §4 の LP はステップ関数例の改善にも使うので、これを ET の排除の双対と読むことはできない。[MO](https://arxiv.org/pdf/0807.5121)・[MV](https://arxiv.org/pdf/0907.1379) |
| Kim–Pilanci, *AI-Assisted Discovery of Convex Relaxations via Dual Agents* | 区間の第一自己畳み込み定数について SDP と双対証明を与え、1.2937 に改善。付録に Fejér–Riesz ブロック、緩和の導出がある。区間での多重度のピークに対する検証可能な双対の直接的な先例。被覆下限と順位幅を併用する有限 ET の実行可能性とは目的が違う。[本文・付録](https://arxiv.org/html/2606.31182v1) |
| *On additive representation functions* (2017) | 有限巡回群の Ruzsa 数の上界と小さな上限に対する下界。全ての法で何らかの一様定数が使えることと、指定した小さい K で任意の法に実解があることを区別する。[出版社 PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6789C7E8157020E146D5211974F7E8DC/S0004972717000302a.pdf/on_additive_representation_functions.pdf) |

## 直近分の照合

Tomar の *Certified lower bounds for the first and the signed third autocorrelation constants* は、区間のビン質量に空間分枝と検証可能な不等式を使う。原稿と本人の GitHub の記述まで確認した。原稿はデータとして Zenodo 23523705、リポジトリには版の異なる 23715655 のリンクもある。レコード本体・全証明ログや査読の確認はしていない。検索結果に出た “2611.00395” と “2610.02333” は公式 arXiv ではそれぞれ異分野の別論文で、この数学原稿の arXiv 識別子としては採録しない。Piterbarg らの公開実装の main で確認できたコミットは6月3日以前で、リンクが今回表示されたことを期間内の新着とは数えない。[Tomar 原稿](https://hexagonmath.org/pdf/2611.00395v1)・[Tomar 実装](https://github.com/tejasvi/autocorrelation-lower-bounds)・[Piterbarg らの履歴](https://github.com/AndreiPiterbarg/sidon-autocorrelation/commits/main/)・[arXiv の識別子 1](https://arxiv.org/abs/2611.00395)・[識別子 2](https://arxiv.org/abs/2610.02333)

## 今回見つからなかったもの

二つの整数列に全和上限・区間被覆・有界な順位差を同時に課し、未固定の (4,1) を LP/SDP 双対で排除した原文は確認できなかった。Grekos らや Borwein らの有限境界の分枝列挙を、点対 LP、低段 SOS、flag algebra の短い双対で置き換えた原文も確認できなかった。手元の SEARCH.md には CNF/LRAT の検査付き有限証明があり、特定接頭辞と自由な全体とで結論が違う。この調査は不存在や優先権を主張するものではない。差分として検討するのは、既知の Sidon 密度双対そのものではなく、整数区間上の被覆・順位制約との結合である。
