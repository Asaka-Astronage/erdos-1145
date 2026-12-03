# 第3回の有限探索

正整数を両側とも1だけ下げ、開始点を s=N₀−2、被覆上端を T=N−2 とする。閉じた有限列では両側同数を要求する。各和に課す上限は区間外を含む。

## ここまでの検算

- 幅0・開始2の既知の正規化上端 0,4,10,45,59 とその直後の UNSAT を、新しい「次の占有座標」を選ぶ実装で全て再現した。[計算](evidence/calibration.json)
- 幅2の12個の四型集合について、被覆が途切れない有限オートマトンの強連結成分を調べた。各型の二重起点和を一度含む閉路は全12組で全ての型に残った。正の遷移だけで巡回させる強化ではこれ以上削れない。[全件](evidence/packet_cycles.json)
- 前回の三つの自由な証人から2～15順位を暫定的に外し、残る順位を必須とする分枝を計1万件検査した。指定した既存順位対を含む完成の全探索で全件 UNSAT。個々の分枝は独立実装による確定前の探索記録であり、自由な上界には使わない。記録

自由な \((3,1)\)・開始点6では、正規化240までの両側24点の証人と、直後241を尽くした独立な座標木が揃った。正整数の最大端点は **242**。前回で独立上界が未完走だった行を確定した。座標木は12,167,987,954節点。[証人](evidence/free314_witness.json)・[座標木](evidence/free314_coordinates.json)・前回の順位木

## 剰余別の二実装と商の行

[主列挙](locked_residues.cpp) は各型の支持を64ビットで回転し、強制された四表示の近傍の位置ごとに、他の起点対で覆える位相差を突き合わせる。[独立検査](verify_locked.py) は二つの初期ずれから形を再生成し、平行移動した実際の整数列をすべて置いて、逆向きに「到達できる位置」のマスクを作る。全部分集合を含む3,840行について、全剰余の被覆、単独の自己和剰余の除去、飽和近傍の被覆の3段階の件数が一致した。重複を除く型組と法3,600件。\(q\ge5\) で残る24配置を、別の行列展開で全検査し、法5、7、9–11の三通りの証明に分類した。件数・[独立照合](evidence/locked_verified.json)・[商の証拠](evidence/quotient_proofs.json)

## 自由な三つの証人の近傍

開始2の既存の各証人を昇順の二座標の組の集合 \(P\) とする。次の未被覆和を覆う新しい解 \(P'\) で \(|P\setminus P'|\le h\) となるものを探した。追加する順位対の数・場所は自由である。新しい順位対の二座標を \([0,T+d]\) に切れるのは、どちらかが \(T\) 以下の順位とその相方を全て残せば \([0,T]\) の被覆を保てるからである。今回の全ての元の証人もこの範囲内にある。

新しい順位対一つと \(P\) を合わせ、交差順位と過剰な和を \(h\) 削除で直せるかを [C++](edit_domain.cpp) と [Python](edit_cnf.py) の二通りで調べ、候補領域が一致することを検査した。Python は異なる \(K+1\) 表示の支持をヒットする。CNF は候補順位対変数、交差禁止、各側の座標の所属、各和の全ての積、被覆、全和上限、\(P\) の不採用変数の逐次カウンタからなる。半径3で三件とも UNSAT。CaDiCaL のテキスト LRAT を独立の RUP 検査器で最後の空節まで確認した。全CNF・証明・SHA256

半径4以上は候補変数を全て載せた単一の CNF が大きくなる。半径4で一つの巨大な証明を作る試行と、穴を逐次追加する緩和は資源・反復制限に達したので、順位対の削除集合の列挙に切り替えた。これ以降は二実装で確定している。

- [第一実装](edit_exact.cpp) は新順位対を一つ置いたときの過剰表示から削除すべき旧順位の集合を分枝し、その最小解を索引にする。\(h\) 個の旧順位を自由化する全組合せで、最初の穴を埋める一つまたは二つの新順位対を置く。自由化した旧順位の再採用も許す。候補域の上界と初期の保持点からの全和上限を使う。
- [第二実装](edit_verify.cpp) は相異なる \(K+1\) 表示の全支持を禁止節として生成し、削除集合ごとに合法な新順位対を列挙する。こちらではちょうど \(h\) 組を捨てて再使用しない。失われた旧一表示和を、新順位を全て使えると緩めても覆えない枝を除く。残りは候補の採否による二分木、または各候補の選択・二候補の積・全和の上下限による独立の SAT で決定する。小さい半径からの検算と合わせて「高々 \(h\)」を尽くす。
- 第一実装が用いた候補は \(|P\setminus P'|\le h\) の必要条件であり、その個別適合性だけから非存在は判定しない。第二実装も各枝で全候補を同時に含める緩和に穴がなければ、そこから実際の両立性を調べる。[実行・検算](exact_batch.py)・[結果一覧](evidence/endpoint_audit.json)

|\((K,d)\)|既存端点、順位数|最短ずれ周期、同時孤立数|最大の検査済み半径 \(h\)|ちょうど \(h\) の全削除集合数|延長に必要な旧順位対の脱落数|
|---|---|---|---:|---:|---:|
|(4,1)|538、40|39、35|6|3,838,380|7以上|
|(4,2)|858、51|51、45|5|2,349,060|6以上|
|(5,1)|1217、66|66、57|5|8,936,928|6以上|

以上は各行の**一つの保存証人**についての結果。旧順位の番号が変わっても同じ座標対なら保持と判定する。反転した別の初期列や他の解が同じ目標に達することはこの検査から排除されない。前回より深い自由例は得られなかった。全和上限を一時越えてよい探索は189試行で完成せず、穴・上限違反を合わせて1だけ残す状態に繰り返し戻った。探索ログ・[第一実装の半径6](evidence/exact41_6.json)・[独立 SAT の半径6](evidence/satverify41_6.json)・[幅2の半径5](evidence/satverify42_5.json)・[上限5の半径5](evidence/satverify51_5.json)

## 接頭辞・有限例外の量化

\(N_0\) を固定する。無限対があれば正規化した各目標 \(T\) に対し、少なくとも一方が \(\le T\) の順位までの閉じた対を取れる。最後の相方は \(\le T+d\) で、その先を除いても \([s,T]\) の被覆を保つ。逆に全ての \(T\) で閉じた有限解があれば、各座標の二つの所属ビットについて対角部分列、同値に有限分枝木の König の補題を取る。順位幅条件は、座標 \(n\) までの A 個数が \(n+d\) までの B 個数以下およびその逆という各固定窓の条件で閉じている。全和上限・開始点以降の各整数の被覆も有限窓で検査できる。極限の両側は無限である。一方が有限なら順位幅から他方も有限となり、余有限被覆に反する。従って一般非存在の有限表示は **全ての \(N_0\) ごとに、ある有限の目標 \(T(N_0)\) で UNSAT** である。一つまたは有限個の開始点だけを尽くしても任意の例外は処理できない。有限接頭辞木に保留順位を許すときは \(d\) 以内に相方を置く余地と尾部での閉じ方を残す。[Nathanson](https://arxiv.org/abs/math/0302155)

## 幅2の二順位成分の有限木

各側の昇順列を二順位ずつ切り、間の二つの境界間隔を**両側とも2以上**とする。各成分は前回の二順位型の指定集合内にある。[順位木](block_rank.cpp) は次の型とその A 起点を置く。最初の穴を \(g\) とすると、次成分の最小 A・B 座標のいずれも既存の反対側最小と足して \(g\) を越す場合は延ばせない。[座標木](block_coordinates.cpp) は各整数ごとに A のみ・B のみ・両側・空を選び、現在までの所属ビットに整合する型を各未完了成分に要求する。最初の穴が確定済み座標より小さい枝は閉じる。目標以下の座標を含む最後の成分を完成するのに \(T+6\) まで見れば十分（型の全座標の直径は高々5）。両木とも被覆範囲外の全和に上限4を課した。各行の達成例を全直積で検算した。[全行の検算](audit_results.py)
|型番号集合|開始2|開始3|開始4|開始5|開始6|開始7|
|---|---:|---:|---:|---:|---:|---:|
|0,1,7,18|≥311|≥311|≥301|≥301|≥301|≥301|
|0,3,9,15|開始不可|≥348|≥337|≥337|≥337|≥337|
|5,10,13,19|開始不可|≥361|≥361|≥361|≥350|≥350|
|6,10,12,14|3|≥300|≥300|≥300|≥300|≥300|
|8,11,14,17|241|241|243|243|245|245|
|2,11,13,16|≥299|≥299|≥299|≥299|≥299|≥282|
|3,11,12,15|≥264|≥264|≥264|≥264|≥264|≥264|
|1,12,16,18|開始不可|242|242|244|244|252|
|6,7,8,14|241|241|243|243|245|245|
|1,2,4,16|開始不可|242|242|244|244|252|
|4,8,9,17|3|≥308|≥308|≥308|≥308|≥308|
|4,5,7,19|≥264|≥264|≥264|≥229|≥229|≥229|

数値だけの欄は両木の最大端点（正整数）。「≥」は時間内に実現した下界。「開始不可」は開始点自身を表せない。各順位木の目標は正規化400、各型集合90秒。開始8以降の未実行・途中の枝は最大値に使わない。開始点を遅らせた下界が表上で小さくなる欄は探索順と打切りによる。同じ前例でより大きな下界が直ちに従うこともある。順位木の生出力例・独立座標木の例

## 再現

この作業フォルダをカレントにして実行する。各プログラムは一スレッド。時間制限つきの探索は機械により生じる下界・節点数が違う。以下の再現例の出力は build 内に書く。保存された証明書を再検査するだけなら再求解は不要である。

```sh
mkdir -p build/tmp
export TMPDIR="$PWD/build/tmp" CLANG_MODULE_CACHE_PATH="$PWD/build/tmp"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
for prog in gap_coordinates block_coordinates locked_residues cyclic_scan mass16 verify_mass mass18 edit_domain edit_exact edit_verify
do
  c++ -std=c++17 -O3 "$prog.cpp" -o "build/$prog"
done
c++ -std=c++17 -O3 block_rank.cpp -o build/block_rank_impl
c++ -std=c++17 -O3 -DUSE_CADICAL -I/opt/homebrew/opt/cadical/include edit_verify.cpp /opt/homebrew/opt/cadical/lib/libcadical.a -o build/edit_verify_sat
python3 -B calibrate.py
build/gap_coordinates 3 1 4 241 1500 > build/free314_recheck.json
build/block_rank_impl 4 0 400 180 8 11 14 17
python3 -B coordinate_batch.py 0 1 2 3 4 5
build/locked_residues < evidence/shape_input.txt > build/locked_subsets.jsonl
cmp build/locked_subsets.jsonl evidence/locked_subsets.jsonl
python3 -B verify_locked.py
python3 -B classify_rows.py
python3 -B singleton_residues.py
python3 -B residue_packets.py
build/cyclic_scan < evidence/shape_input.txt > build/residue22.jsonl
build/mass16 < evidence/shape_input.txt > build/mass16.jsonl
build/verify_mass < evidence/shape_input.txt > build/mass_by_coordinates.txt
build/mass18 48 112 diagonal < evidence/shape_input.txt > build/mass18_recheck.jsonl
python3 -B verify_mass18.py
python3 -B exact_batch.py 5 900 41 42 51
python3 -B exact_batch.py 5 900 41v 42s 51s
python3 -B exact_batch.py 6 900 41 41s
python3 -B shared_grid.py
./check_lean.sh
python3 -B audit_results.py
```

\(h=2,3\) の単一 CNF の再作成は、保存済みの候補領域を使ってそれぞれ `python3 -B edit_cnf.py 2 150`、`python3 -B edit_cnf.py 3 150`。LRAT には各名前の JSON に SHA-256 と RUP 行数を添えた。例えば半径3の三件は順に150,824、31,235、33,970の RUP 行をもつ。このコードは中断回の CNF 作成・RUP 検査関数を読み込み、新しい候補領域・削除制約について用いている。CNF とテキスト LRAT

```sh
python3 -B - <<'PY'
import hashlib,json
from pathlib import Path
from checked_cores import verify
for f in sorted(Path('evidence/certificates').glob('*.cnf')):
    p=f.with_suffix('.lrat');r=json.loads(f.with_suffix('.json').read_text())
    assert hashlib.sha256(f.read_bytes()).hexdigest()==r['cnf_sha256']
    assert hashlib.sha256(p.read_bytes()).hexdigest()==r['lrat_sha256']
    assert verify(f,p)==(r['checked_RUP'],r['deletions'])
    print(f.stem,r['checked_RUP'])
PY
```

整数周期の総本数16までは型対別の計算と、一側ずつ集約して掛ける [独立な座標計算](evidence/mass_independent.txt) を照合した。総本数18についても位数2の剰余に上げる各自己成分の可能な範囲を別に生成し、全34行で一致した。[独立検査](verify_mass18.py)・[1,507,840配置の結果](evidence/mass18_verified.json)

定理7・系16の有限標本は両側559順位、最小間隔55で、全559²個の順序付き和の上限は4。低位だけで55個の良い三連窓がある。三本の星、三つの異なる一順位で交わる三角形、同差四組による六中心について、全ての両隣に四表示があり、選んだ全順位との交差がないことを直接検査した。[座標の復元情報・中心・全交差数](evidence/shared_grid.json)

周期64・68の後段の検査は以下で再現できる。\(P=24\) の起点支持では、小さな支持を一点ずつ増やし、自己和支持が6を超えれば切る。\(P=25\) で重み1を含む法68の検査では各側の原点質量を2倍して整数座標分布を作り、その全畳み込みを2で割って出力を再現する。全型と位相を走査した。[定理18の有限支持](evidence/mass24_support.json)・法68と重み1

```sh
python3 -B mass24_support.py
c++ -std=c++17 -O3 mass25.cpp -o build/mass25
build/mass25 68 < evidence/shape_input.txt > build/mass25_68.jsonl
cmp build/mass25_68.jsonl evidence/mass25_68.jsonl
```

同じファイルの mode=32 は法68の最後の二型の二点軽量分布を検査する。`python3 -B mass25_four.py` は軽い分布が四点均等の場合の上界を計算する。位数2の部分群で均等な二点は商の法34で数学的に除いた。法68については倍にした起点分布を周期項と点質量に分ける別実装も実行した。

```sh
c++ -std=c++17 -O3 verify68.cpp -o build/verify68
build/verify68 < evidence/shape_input.txt
python3 -B mass25_four.py
```
