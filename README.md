# Flip components and prescribed orders for degree-bounded triangulations of width-one lattice trapezoids

**v1.0.0** · 2026-12-24 · [日本語](#日本語)

Which triangulations can you reach without exceeding a vertex degree bound?
On a nonempty width-one board with at least two intervals per row,
you only need to compare the arrival orders at the interior vertices of capacity one.
Once reachability is known, the distance counts reversed comparisons among all bottom–top interval pairs.

```sh
python3 -B check_packet.py
```

The last line should read `PASS P 25/25, orders 30/30, denominators 6/6`.
Run from a clean copy of this directory with Python 3.12, g++ and pdftotext.
Repeat with `python3 -OB check_packet.py`. Both modes propagate to child
Python processes and use temporary output directories.

## Reading the result

[Paper](paper.pdf) · [TeX](paper.tex) · [Claim index](claims.json) · [Tables](TABLES.md) · [Evidence and limits](VERIFICATION-RECORD.md) · [Reader comments and changes](changes.md)

Keep the coordinate labels and use every lattice point. At every vertex,
including the four endpoints, choose a positive integer capacity. Add it
to 3 inside a row or 2 at its ends to obtain the degree bound, counting
boundary edges. Read faces from the left leg. Record B or T according to
which row advances. Retain a letter when it arrives at an interior vertex
of original capacity one.

For example, give both rows capacities (2,1,2). BBTT and BTBT both reduce
to BT. They differ by one legal flip. TBTB reduces to TB and lies in
the other component. In general, distance inside a component counts the
disagreements among all mn comparisons, including unmarked intervals.

If the two rows have a and b marks, the largest component count is
binom(a+b,a) when lengths and capacity placements may vary. For every
pair of counts one board realizes all merges. With either count zero
a nonempty board is connected. An empty board has zero components.

With at least one interval per row, fix a merge of the original marks.
D decides feasibility and finds a coordinate witness if possible. C counts
members, including zero. H returns the immediate neighbors of a member,
reporting either missing side. K maps members in B < T order to ranks
starting at zero and back. An empty class has no valid rank. G applies
the same bijection to tuples in one fixed class. See the paper for the
distinct input and arithmetic models.

## Replay and build

Use a clean directory with no extra files except Git metadata. The manifest
covers every file except itself. The checker validates inventory, the article
and the measured tables, including the Poppler layout extraction of the PDF.
To keep outputs, add `--output` followed by a new directory outside this tree.
The seven earlier tables are regenerated. The five rank tables use live
queries against fixed coordinates. [The record](VERIFICATION-RECORD.md)
identifies inputs and counts. No downloads are needed for replay.

Tested on Debian 13 x86-64, CPython 3.12.14 (standard library, default
4,300-digit limit), g++ 14.2.0 with C++17 and -O2, and Poppler 25.03.0.
Allow a writable temporary directory. To rebuild the PDF, use Bash and
pdfTeX 1.40.26 (TeX Live 2025/dev, Debian). Packages include
fontenc, lmodern, amsmath, amssymb, amsthm, booktabs, microtype, geometry,
xcolor and hyperref. Keep the relative output name for the PDF trailer ID.

```bash
set -e
work=$(mktemp -d)
cp paper.tex "$work/"
(
  cd "$work"
  mkdir build
  export SOURCE_DATE_EPOCH=1797840000 FORCE_SOURCE_DATE=1 TZ=UTC
  for run in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build paper.tex
  done
)
cmp paper.pdf "$work/build/paper.pdf"
```

The final comparison tests byte identity on the recorded toolchain.
Font or engine changes may alter the bytes.

## Scope and verification

The claims exclude zero capacities, wider strips, arbitrary fixed-position
attainment and distance across components.

On 2026-12-22 all eight [modules](formal/README.md) passed type checking
with the official release of Lean 4.35.0. For each of the four main
declarations Lean reported only `propext`, `Classical.choice` and `Quot.sound`.
They cover bounded heights and comparison tables, reachability on tables,
the component bound and its attainment. The paper proves the coordinate
correspondence, degree and flip rules, shortest distances and D, C, H and K.

The sources reviewed through 22 December 2026 yielded no earlier Q or R
under the same model and quantifiers. Gopalan et al. give the distance
formula in Lemma 4.3. Q uses both the cycle obstruction and the source
flip from the proof of Lemma 4.9. [Pitman (2011)](https://dmtcs.episciences.org/articles/534/download)
(Lemma 8 and Corollary 9) gives the general reachability test for binary
clauses on distinct variables. Here the path changes only differing
variables, so the four endpoint units stay satisfied.
[Scharpfenecker (2017)](https://d-nb.info/1135665176/34) states the cycle
test in the proof of Theorem 43. Pitman's Theorem 10 bounds the component
count by 2^k for k complementary pairs of nontrivial strongly connected
components. Q locates the chains from the degree bounds. R realizes all
binom(a+b,a) merges on one board for each pair of mark counts.
The second OpenAlex page of citations to Gopalan et al. and ECCC reports
TR15-101 and TR16-024 remain unread. Priority is open.

Before release, an AI reader (Claude Opus 5.6) who had no role in
preparing the manuscript checked the proofs, compared the claims with its own
enumeration on small boards and reran the finite checks. It did not run Lean.
This was an internal check. The manuscript has had no external peer review.

## Acknowledgments and use of AI

I thank Kaibel and Ziegler for the shuffle description, Eppstein for
the unrestricted flip graph analysis, Gopalan and coauthors and
Schwerdtfeger for the Boolean results and correction, and the authors
cited in the paper for the foundations of the comparison and algorithms.

OpenAI Codex helped derive the component criterion and the construction
attaining the bound. It drafted proofs and the eight Lean modules, wrote
and ran numerical and boundary checks, and prepared the English manuscript
and accompanying files. Codex and Anthropic's Claude reviewed prior work.
Anthropic's Claude Fable helped select results and define the scope.
The records give no model versions for Codex, Fable or the Claude literature
review.
Tatsuhiko Takimoto takes responsibility for the claims and presentation.

## License

Code and Lean sources use [Apache-2.0](LICENSE). The article, documentation
and data use [CC BY 4.0](CC-BY-4.0.txt). See [LICENSE-NOTICE.txt](LICENSE-NOTICE.txt)
and [CITATION.cff](CITATION.cff).

## 日本語

### 頂点ごとに次数を制限した幅1格子台形のフリップ成分と指定順

v1.0.0（2026年12月24日公開）

全格子点の座標ラベルを固定し、四端を含む各点に正整数の容量を与えます。
境界辺も数え、列の内点は3、端点は2に容量を足した値を次数の上限とします。
上下各2区間以上で許容分割があるとき、左から面を読んで、元容量1の内点に着く順が
一致すれば、かつそのときに限り、合法な交換で移り合えます。同じ成分の距離は
上下の全 mn 区間対のうち順が異なる対の数です。

まず一式の直下で `python3 -B check_packet.py` を実行します。末尾は
`PASS P 25/25, orders 30/30, denominators 6/6` です。
`python3 -OB check_packet.py` でも同じ検査ができます。必要な版と組版手順は
上の Replay and build にあります。旧7表を再生成し、順位側5表は同梱の
固定座標目録に対して実際に照会します。

上下の印数 a,b を固定し、列長と容量配置を選ぶと、成分数の最大は
binom(a+b,a) です。各組で一つの盤に全順を実現できます。片側の印が0なら
非空で1成分、許容分割がなければ0成分です。容量0や任意の固定位置での達成は範囲外です。

上下各1区間以上では、指定順の可否と証人、空群を含む個数、所属分割の直前・直後と
各側の欠値、B < T での零始まりの順位と逆順位を扱います。付録 G は同じ群での系です。
[主張一覧](claims.json)と[検証記録](VERIFICATION-RECORD.md)に根拠を示します。

2026-12-22 に公式 Lean 4.35.0 で [8 本](formal/README.md)すべてが型検査を通りました。
主な 4 宣言がそれぞれ使う公理は `propext`、`Classical.choice`、`Quot.sound` だけです。
対象は有界な高さ列と合法な比較表の対応、表の上での到達判定・成分数の上界・達成です。
座標と語の対応、実際の次数、フリップ、最短距離、D・C・H・K は紙上で証明します。

2026年12月22日までに調べた範囲では、同じ模型・量化の Q・R は見つかりませんでした。
Q は Gopalan ほかの補題 4.9 の証明にある閉路上の制約と反転の手順を使います。
一般の到達判定は Pitman（2011）の補題 8・系 9 と Scharpfenecker（2017）の定理 43 の証明にあります。
Pitman は異なる変数の二項節を仮定します。ここでは二解で値の異なる変数だけを変える経路を使うと、
四端の単位節も保てます。Pitman の定理 10 は非自明な強連結成分の相補対の数 k から上界 2^k を与えます。
Q は次数から鎖の位置を特定し、R は印数の各組で全ての並べ方を一つの盤に実現します。
OpenAlex の未読分と未読の ECCC TR15-101・TR16-024 があり、優先権は未確定です。

公開前に原稿の作成に関わっていない AI（Claude Opus 5.6）が証明を読み、
小さい盤を独自に列挙して主張と照合し、有限範囲の検査を再実行しました。
この読み手は Lean を実行していません。外部査読は受けていません。[指摘への対応表](changes.md)も参照できます。

分割を語で表す方法や論理解の距離を明らかにした先行研究の著者の方々に感謝します。
OpenAI の Codex は成分判定と上界を達成する構成の導出に関わり、証明と Lean 8 本の
原稿を書き、数値と境界例の検査を実装・実行して、英語稿と配布物を作成しました。
Codex と Anthropic の Claude が先行研究を調べ、Anthropic の Claude Fable が
掲載結果と範囲の選定を補助しました。Codex、Fable、文献調査を担当した Claude の
モデルの版は記録にありません。
主張と記述の責任は著者 Tatsuhiko Takimoto が負います。自作コード・Lean は Apache-2.0、
論文・文章・データは CC BY 4.0 です。
