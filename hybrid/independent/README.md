# 12³の直交断面検査を別実装で照合

3方向の平面を1枚ずつ固定し、交線に沿う2点の組をキーに残りの平面を調べる。発想はArtificialZengの[研究報告016](https://github.com/ArtificialZeng/AI-Has-Taste/blob/6f46223f8687f022177b02005b5c314b04dfdc76/studies/FourLayers/README.md#L53-L67)に基づく。実装は同資料中のプログラムと分けた。24点面は `../../results/full-12.txt`（Lean の `CheckPool12.lean` で照合済み）を共用する。

## 結果

**277点以上を置けるケースは0件**。各平面のカタログの完全性に依存する有限計算である。上界 a(12) ≤ 276 の Lean 4 による形式証明は [lean/Bound276.lean](../../lean/Bound276.lean) にある。

| 検査段階 | 残数 |
|---|---:|
| 交線が一致する直交3面の組 | 46,349,713 |
| 3点共線を含まない組 | 5,639,103 |
| 各方向の満杯候補とz方向の23点候補を検査 | 2,995 |
| x方向の23点候補も検査 | 22 |
| y方向の23点候補も検査 | 0 |

別途、279点以上を仮定すると満杯の候補が3枚以上ずつ存在する組は[6件](full-residual.txt)だけだった。いずれも固定面の位置は (1,1,1)。23点面の全カタログを使わず、その場で23点を置けるか検査して[6件とも除外した](upper278.log)。この計算だけで278以下が得られる。

## 範囲の削減

276+t点以上を仮定すると各方向に少なくともt枚の満杯面が必要になる。各方向で最も中心に近い満杯面を1枚選ぶ。各軸を反転し、次に並べ替えると、3枚はそれぞれ x、y、z の位置で、0 ≤ x ≤ y ≤ z ≤ 5。これが全56通りを調べる根拠である。同距離のもう一方の満杯面も許す。配置の対称性は仮定しない。

選んだ3面 A・B・C が共有する3本の交線で選択点が一致するかを調べる。3枚の和集合に同一直線上の3点がある場合、各点がちょうど1枚の面に載っている場合だけ調べればよい。2点が同じ面に載れば、その直線全体がこの面に含まれるからである。そこでAとBの各1点から直線上の他の格子点を列挙し、Cの選択点とぶつかるかを調べる。

次に選択済みの点の組による禁止位置を調べる。残りの各平面が24点を置けるためには、他の2軸の固定面との交線がどちらも一致し、禁止位置を踏まず、最初に選んだ面より中心に近くないことが必要である。候補の枚数が足りない場合を除外する。さらにz方向で24点の候補がない面は23点を置くことが可能か調べ、不可能なら22点を上限とする。この合計が276+t未満なら仮定に反する。

`residual.cpp`は残った組ごとに全選択点の集合を作り直し、2点の全組から禁止位置を計算し直す。座標を入れ替え、同じ上限の計算をx、y方向にも適用する。別々の面の候補同士が整合するかまでは要求しない。この緩和によって実現可能な配置は脱落しない。

## 実行

Ubuntu x86-64、GCC 13、OpenMPを使用。作業場所はこのディレクトリ。標準エラーに集計、標準出力に未解決の組合せが出る。各行の最後の7個の数は、上限が276+1点から276+7点以上の未解決数で、指定したt未満は省略してゼロとする。未解決数が全区間で0なら上界が276+t−1に下がる。

```bash
export OMP_NUM_THREADS=5
g++ -std=c++20 -O3 -fopenmp -march=native cross.cpp -o /dev/shm/ind-24
/dev/shm/ind-24 3 < ../../results/full-12.txt | LC_ALL=C sort | cmp - full-residual.txt
g++ -std=c++20 -O3 -fopenmp -march=native -DNEAR cross.cpp -o /dev/shm/ind-near
/dev/shm/ind-near 3 < ../../results/full-12.txt
```

`NEAR` は必要な23点面だけその場で、1行だけを1点とし、他行を2点として列挙するモード。探索ノード上限に達したら可能性を残す。次の `PACKED` は23点面をあらかじめすべて列挙するモードである。全平面データのサイズは191,491,296バイト。小端形式の2バイト整数12個で1枚を表し、各整数の下位12ビットが1行の選択点となる。

```bash
mkdir -p /dev/shm/ind-23
g++ -std=c++20 -mavx2 -mpopcnt -O3 -pthread ../nofull/near.cpp -o /dev/shm/ind-23/near
(cd /dev/shm/ind-23 && ./near 36 binary && cat near??.bin > all.bin)
set -eo pipefail
g++ -std=c++20 -O3 -fopenmp -march=native -DPACKED cross.cpp -o /dev/shm/ind-packed
/dev/shm/ind-packed 1 /dev/shm/ind-23/all.bin < ../../results/full-12.txt | LC_ALL=C sort > /dev/shm/ind-23/survivors.txt
cmp /dev/shm/ind-23/survivors.txt packed-residual.txt
g++ -std=c++20 -O3 -march=native residual.cpp -o /dev/shm/ind-other
/dev/shm/ind-other /dev/shm/ind-23/all.bin /dev/shm/ind-23/survivors.txt < ../../results/full-12.txt
```

23点面の全カタログのSHA-256は `de23c3f6ef158289f2e7b78fe5cf787a7d2b886f2f31f45005ff489baca58910`。[初段の出力](packed.log)と[残った組の検査結果](residual.log)を記録した。`packed-residual.txt` は左から固定位置x・y・z、24点面カタログでの3枚の0始まりの行番号、初段の上限から276を引いた値である。
