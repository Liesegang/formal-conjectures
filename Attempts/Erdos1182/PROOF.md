# Erdős 問題 #1182 の証明の解説

2026-11-28 作成。§1〜§12 は (i)（$f(n)$ の大きさ）、§13 は同日に追記した (ii)・(iii)（$F(n)$）を扱う。

- 機械検証済みなのは [Main.lean](Main.lean) である。この文書はそれを人が追うための解説で、文書自体は検証されていない。食い違いがあれば Lean 側が正しい。
- 証明は AI（Claude）がこのセッションで設計し、Lean で書いた。人はまだ読んでいない。
- 各節の見出しに、対応する Lean の節名（`…Part`）と定理名を付けた。
- 「十分大きい $N$」の閾値は天文学的に大きい。結果は漸近的なものである。

## 1. 主張

### 1.1 定義（Formal Conjectures のもの）

- $R(K_3,G)$ は、$N$ 頂点のどのグラフ $C$ についても「$C$ が三角形を含む」か「$G$ が補グラフ $C^c$ に含まれる」が成り立つ最小の $N$ である（`SimpleGraph.graphRamsey`）。
- $n$ 頂点のグラフ $G$ が 3-good とは $R(K_3,G)=2n-1$ のことである（`IsTriangleGood`）。
- $f(n)$ は、$n$ 頂点の連結な 3-good グラフの辺数の最大値である（`Erdos1182.f`）。

連結な $G$ では常に $R(K_3,G)\ge 2n-1$ である（$K_{n-1,n-1}$ を赤く塗る。`ramsey_ge`）。したがって「3-good でない」は次と同値になる。

> $2n-1$ 頂点の三角形なしグラフ $C$ で、$V(G)$ から $V(C)$ へのどの単射も $G$ のある辺を $C$ の辺に写すものがある。

以下、この性質を「$C$ は $G$ をブロックする」と呼ぶ。

### 1.2 定理

**定理 1**（`erdos_1182_i`）。
$$f(n)=\Theta\bigl(n^{3/2}\sqrt{\log n}\bigr).$$

Lean での文は `(fun n ↦ (f n : ℝ)) =Θ[atTop] (fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n))` である。Formal Conjectures の `erdos_1182.parts.i` は右辺が未定の `answer` になっている。その `answer` を上の関数に置き換えた文と型が一致することを、`Main.lean` の末尾近く（`erdos_1182_i_statement_with%`）で機械的に確かめている。

定理 1 は次の二つから従う。

- **定理 2（下界、既知）**。ある $A>0$ があり、十分大きい $n$ で $f(n)>A\,n^{3/2}\sqrt{\log n}$（`f_lower`、Burr–Erdős–Faudree–Rousseau–Schelp 1980 の定理 2）。
- **定理 3（上界）**。$f(n)=O\bigl(n^{3/2}\sqrt{\log n}\bigr)$（`f_isBigO_upper`）。

定理 3 が今回の中心である。査読済みの文献では見つけられなかった（§11）。

問題の残りの部分である (ii) と (iii) は $F(n)$ についての既知の結果で、§13 で証明する。

## 2. 下界の概要（`ShearerPart`、`LowerPart`）

証拠となるグラフは $K_1+(tK_k\cup sK_1)$ である。中心の 1 頂点を、$t$ 個の互いに交わらない $k$ クリークと $s$ 個の孤立点のすべてに結ぶ。頂点数は $n=tk+s+1$、辺数は $t\binom k2$ 以上である。

1. $R(3,k)\le s$ なら、このグラフは $2n-1$ 頂点のどの三角形なしグラフ $C$ の補グラフにも埋め込める（`star_embeds`）。$C$ の頂点 $x_0$ の次数が $n$ 以上なら、その近傍は独立集合なので $C^c$ に $K_n$ がある。そうでなければ中心を $x_0$ に置き、$x_0$ の非近傍の中から独立な $k$ 集合を $t$ 個、順に取る。
2. 三角形なしで最大次数 $d$ の $N$ 頂点グラフには大きさ $N\log_2 d/(4d)$ 以上の独立集合がある（Ajtai–Komlós–Szemerédi、Shearer 型の評価。`exists_indepSet_of_cliqueFree`）。これから $4k^2\le N\log_2 k$ なら $R(3,k)\le N$ が出る（`ramsey3_of_log`）。
3. $k=\lfloor\sqrt{n\log n}/8\rfloor$、$s\approx n/2$ と取ると $R(3,k)\le n/2\le s$ が成り立ち、辺数は $tk^2/2\approx nk/4$ の程度になる。

Lean では $A=1/257$、$n\ge 2^{24}$ で証明している。

## 3. 上界の方針

### 3.1 ブロッカー命題（`ReductionPart`）

**定義**（`BlockerAt A N`）。頂点数 $k$（$1\le k\le N$）、最大次数が $N^{9/10}$ 以下、辺数が $A\,k\sqrt{N\log N}$ 以上のどのグラフ $H$ に対しても、$N$ 頂点の三角形なしグラフ $C$ で $H$ をブロックするものがある。

**定義**（`BlockerStatement`）。ある $A\ge 1$ があり、十分大きいすべての $N$ で `BlockerAt A N` が成り立つ。

**定理 4**（`blockerStatement`）。`BlockerStatement` は成り立つ（$A=1000$）。

### 3.2 次数分割による帰着（`f_isBigO_of_blocker`）

`BlockerStatement` から定理 3 が従う。$N=2n-1$、$d=\lfloor N^{9/10}\rfloor$、$k=\lceil A\sqrt{N\log N}\rceil$ と置く。

1. $n$ 頂点のグラフ $G$ の辺数が $8kn$ 以上なら、ちょうど $8kn$ 本の辺を持つ部分グラフ $G_0$ を取る。
2. $U$ を $G_0$ での次数が $d$ を超える頂点の集合、$h=\lvert U\rvert$ とする。$h(d+1)\le 16kn$ なので、$n$ が大きければ $2h\le d$ かつ $2h\le n$ である。
3. $G_0$ の辺を、$U^c$ の内部、$U$ の内部、$U$ と $U^c$ の間の三つに分ける。内部のどちらかが全体の 4 分の 1 以上を占めるか、間の辺が半分以上を占める。それに応じて次の $H$ を取る。
   - $U^c$ の内部の辺。頂点集合は $S=U^c$、次数は $d$ 以下。
   - $U$ の内部の辺。$S=U$、次数は $h$ 以下。
   - $U$ と $T$ の間の辺。$T$ は $U^c$ の頂点のうち $U$ への隣接が多い順に $h$ 個。$S=T\cup U$、次数は $2h$ 以下。
4. どの場合も、$H$ は $S$ の中に辺を持ち、最大次数は $d$ 以下、辺数は $k\lvert S\rvert$ 以上になる。`BlockerAt A N` を $S$ 上の $H$ に使うと、$H$ をブロックする三角形なしグラフ $C$ が得られる。$C$ は $G$ もブロックするので、$G$ は 3-good でない。

これで $f(n)\le 8kn\le(16A+8)\,n^{3/2}\sqrt{\log n}$ となる。

### 3.3 定理 4 の方針

$K_N$ 上の三角形なし過程を、最初の $I\approx 0.0075\,N^{3/2}\sqrt{\log N}$ 歩だけ走らせる。$H$ の埋め込み（高々 $N^k$ 個）のそれぞれについて、その像の辺が一本も選ばれない確率が $N^{-k}/8$ 以下であることを示す。すると、すべての埋め込みの像に辺を持つ履歴が存在し、選ばれた辺の全体が求める $C$ になる。

そのために、過程の統計量（開いた対の数など）が決定論的な軌道の近くにとどまることを、ポテンシャル関数で示す。

## 4. 過程を有限の和で扱う（`ProcPart`）

### 4.1 状態と開いた対

- 状態は、選ばれた対の集合 $J$ である。履歴は対のリスト $s$（新しい順）で、$J=$ `s.toFinset`、歩数は $i=\lvert s\rvert$ とする。
- 対 $uv$ が **開いている** とは、$u\ne v$、$uv\notin J$、かつ $u$ と $v$ に $J$ での共通隣接点がないことである（`Op J u v`）。開いた対を加えても三角形はできない。
- $O(J)$ を開いた対の集合、$Q=\lvert O(J)\rvert$ とする。
- 一歩は、$O(J)$ から一様に 1 つ選んで $J$ に加える操作である。開いた対だけを選んできた履歴を **正当** と呼ぶ（`Valid`）。正当な履歴の $J$ は三角形を含まない（`Valid.tf`）。

### 4.2 期待値の再帰

測度論は使わない。履歴の関数 $F$ に対し、履歴 $s$ から $r$ 歩進んだ後の $F$ の期待値を再帰で定める（`massFrom`）。

$$\mathrm{mass}_0(F,s)=F(s),\qquad \mathrm{mass}_{r+1}(F,s)=\frac{1}{\lvert O(s)\rvert}\sum_{e\in O(s)}\mathrm{mass}_r(F,\,e::s).$$

線形性と単調性が成り立つ。$\mathrm{mass}_r(F,s)>0$ なら、長さ $\lvert s\rvert+r$ の履歴 $t$ で $F(t)>0$ となるものがある（`exists_of_massFrom_pos`）。存在証明にはこれだけを使う。

### 4.3 主補題（最初の失敗についての和集合上界）

履歴の性質 $\mathcal G$（「良い」）を固定する。$s$ のすべての接尾辞（過去の時点）が良いことを $\mathcal G^{\ast}(s)$ と書く（`GoodAll`）。

**補題 5**（`massFrom_goodAll_ge`）。有限個の非負関数 $\Psi_c$ と正の数 $\Lambda_c$ が次を満たすとする。

- (a) $\mathcal G^{\ast}(s)$ かつ $\lvert s\rvert<I$ なら $O(s)\ne\emptyset$。
- (b) 同じ条件の下で $\sum_{e\in O(s)}\Psi_c(e::s)\le\lvert O(s)\rvert\,\Psi_c(s)$（優マルチンゲール性）。
- (c) 同じ条件の下で、$e\in O(s)$ かつ $e::s$ が良くないなら、ある $c$ で $\Psi_c(e::s)\ge\Lambda_c$。

このとき $\mathcal G^{\ast}(s)$ かつ $\lvert s\rvert+r=I$ なら
$$\mathrm{mass}_r\bigl(\mathbf 1[\mathcal G^{\ast}],s\bigr)\ \ge\ 1-\sum_c\frac{\Psi_c(s)}{\Lambda_c}.$$

**証明**。$r$ についての帰納法。$e::s$ が良ければ帰納法の仮定を使う。良くなければ (c) から $\sum_c\Psi_c(e::s)/\Lambda_c\ge 1$ なので、$1-\sum_c\Psi_c(e::s)/\Lambda_c\le 0\le\mathrm{mass}_r$ である。どちらの場合も $1-\sum_c\Psi_c(e::s)/\Lambda_c\le\mathrm{mass}_r(\cdot,e::s)$ が成り立つ。これを $e$ について平均し、(b) を使う。∎

ポイントは、(b) を「良い履歴の上でだけ」示せばよいことである。停止時刻を別に導入する必要がない。

## 5. 一歩の数え上げ（`StepPart`）

状態 $J$（三角形なし）に対し、次の量を使う。

- $X_J(u,v)=\{w: uw,\ vw\ \text{がともに開いている}\}$
- $Y_J(u,v)=\{w: uw,\ vw\ \text{の一方が}\ J\ \text{にあり、他方が開いている}\}$
- $\deg_J(u)$、$\mathrm{cod}_J(u,v)$（共通隣接点の数）

$w\in Y_J(u,v)$ のとき、$uw$ と $vw$ のうち開いている方が選ばれると、$uv$ は閉じる。$Y$ は「$uv$ を閉じる選び方の数」である。

開いた対 $e=ab$ を加えた状態を $J'=J\cup\{ab\}$ とする。次の等式が厳密に成り立つ。

| | 等式 | Lean |
|---|---|---|
| (5.1) | $\lvert O(J')\rvert=\lvert O(J)\rvert-1-\lvert Y_J(a,b)\rvert$ | `card_openSet_insert` |
| (5.2) | $\sum_{e\in O(J)}\lvert X_J(u,v)\setminus X_{J\cup e}(u,v)\rvert=\sum_{w\in X_J(u,v)}\bigl(2+\lvert Y_J(u,w)\rvert+\lvert Y_J(v,w)\rvert\bigr)$ | `sum_Xset_removed` |
| (5.3) | $\sum_{e\in O(J)}\lvert Y_{J\cup e}(u,v)\setminus Y_J(u,v)\rvert=2\,\lvert X_J(u,v)\rvert$ | `sum_Yset_gained` |
| (5.4) | $\sum_{e\in O(J)}\lvert Y_J(u,v)\setminus Y_{J\cup e}(u,v)\rvert=\sum_{w\in Y_J(u,v)}\bigl(1+\lvert Y_J(p_w)\rvert\bigr)$ | `sum_Yset_lost` |
| (5.5) | $\sum_{e\in O(J)}\lvert (W\cap O(J))\setminus(W\cap O(J\cup e))\rvert=\sum_{f\in W\cap O(J)}\bigl(1+\lvert Y_J(f)\rvert\bigr)$ | `sum_W_lost` |

(5.2)〜(5.4) では $uv$ は開いているとする。$p_w$ は $uw$、$vw$ のうち開いている方である。$X$ は減るだけである（`Xset_insert_subset`）。(5.5) の $W$ は対の任意の集合である。

一歩の変化の大きさは次のとおり抑えられる。

- $X(u,v)$ から消える頂点は $\{a,b\}\cup N_J(a)\cup N_J(b)$ に含まれる（`Xset_removed_subset`）。
- $Y(u,v)$ に入る頂点は高々 2 個（`Yset_gained_card_le`）。$e\ne uv$ なら、出る頂点は高々 $2+{}$（余次数の上界）個（`Yset_lost_card_le`）。
- $\deg(u)$ は高々 1 増え、変わるのは高々 $N$ 通りの $e$ である。$\mathrm{cod}(u,v)$ は高々 1 増え、変わるのは高々 $\deg(u)+\deg(v)$ 通りの $e$ である。
- $W$ の開いた対の減少は $\mathbf 1[ab\in W]+\#\{x: ax\in W,\ xb\in J\}+\#\{x: bx\in W,\ xa\in J\}$ 以下（`W_lost_card_le`）。

## 6. 軌道と誤差（`TrajPart`）

### 6.1 軌道

$M=\binom N2$ と置く。$(\hat Q_i,\hat x_i,\hat y_i)$ を、§5 の等式で個々の量を平均値に置き換えた再帰で定める（`traj`）。

$$\hat Q_0=M,\quad \hat x_0=N-2,\quad \hat y_0=0,$$
$$\hat Q_{i+1}=\hat Q_i-1-\hat y_i,\qquad \hat x_{i+1}=\hat x_i-\frac{\hat x_i(2+2\hat y_i)}{\hat Q_i},\qquad \hat y_{i+1}=\hat y_i+\frac{2\hat x_i-\hat y_i(1+\hat y_i)}{\hat Q_i}.$$

閉じた式は使わない。直観としては、$t=i/N^{3/2}$、$q(t)=e^{-4t^2}$ と置くと $\hat Q\approx\tfrac{N^2}{2}q$、$\hat x\approx Nq^2$、$\hat y\approx 4t\,q\sqrt N$ である（Bohman の解析と同じ形）。

歩数の上限は、$\gamma=1/2000$ として
$$I=\Bigl\lfloor\frac{\sqrt\gamma}{3}\,N^{3/2}\sqrt{\log N}\Bigr\rfloor$$
である（`horizon`、`hor`）。この範囲では $q\ge N^{-\gamma}$ にとどまる。

**補題 6**（`traj_facts`）。$N$ が十分大きければ、$i\le I$ で次が成り立つ。$a_i=(1+\hat y_i)/\hat Q_i$ と置く。

- $M N^{-\gamma}\le\hat Q_i\le M$
- $0\le\hat y_i\le 9\,i\,\hat Q_i/N^3$
- $0<\hat x_i\le(N-2)(\hat Q_i/M)^2$
- $a_i\le 1/N$、$\ \sum_{j<i}a_j\le\gamma\log N$

証明の要点は三つである。$\hat Q_{i+1}=\hat Q_i(1-a_i)$ なので $\sum_j a_j\le\log(M/\hat Q_i)$ となる。$\hat x_{i+1}/\hat x_i=1-2a_i\le(1-a_i)^2$ から $\hat x$ の評価が出る。$\hat y_{i+1}/\hat Q_{i+1}=\hat y_i/\hat Q_i+2\hat x_i/(\hat Q_i\hat Q_{i+1})$ から $\hat y/\hat Q$ の評価が出る。

### 6.2 誤差列

許す誤差 $(e^X_i,e^Y_i,e^Q_i)$ も再帰で定める（`err`）。$\kappa_i=e^Q_i/\hat Q_i$ と置く。

$$e^X_0=N^{17/20},\qquad e^Y_0=N^{7/20},\qquad e^Q_0=0,$$
$$e^Q_{i+1}=e^Q_i+e^Y_i,\qquad e^X_{i+1}=e^X_i+D^X_i,\qquad e^Y_{i+1}=e^Y_i+D^Y_i,$$
$$D^X=\frac{2(2+2\hat y)e^X+8\hat x\,e^Y+8\hat x(2+2\hat y)\kappa}{\hat Q},\qquad D^Y=\frac{2e^X+8\kappa\hat x+e^Y(1+2\hat y+e^Y)+2\kappa(\hat y+e^Y)(1+\hat y+e^Y)}{\hat Q}.$$

$D^X$、$D^Y$ は「統計量が誤差の範囲内にあるときに、期待される変化が軌道の変化からずれうる最大幅」である（`xdrift_up`、`xdrift_down`、`ydrift_up`、`ydrift_down`）。誤差は自己修正を使わず、単に積み上げる。歩数が短いので、それでも足りる。

**補題 7**（`err_facts`）。$N$ が十分大きければ、$i\le I$ で
$$N^{17/20}\le e^X_i\le N^{-1/20}\hat x_i,\qquad N^{7/20}\le e^Y_i\le N^{-1/20}\bigl(\hat y_i+N^{9/20}\bigr),\qquad 0\le e^Q_i\le N^{-1/20}\hat Q_i.$$

証明は Gronwall 型の帰納法である。増幅率は $\exp\bigl(O(\sum_j a_j)\bigr)=N^{O(\gamma)}$ で、$\gamma$ を小さく取ってあるので $N^{-1/20}$ の余裕に収まる。

## 7. 良い履歴（`GlobalPart`）

対の集合の族 $(W_c)_c$ と実数 $m$ を固定する（後で、$W_c$ は $H$ の埋め込みの像の辺集合、$m=e(H)$ とする）。正規化の列を
$$g_0=1,\qquad g_{i+1}=g_i(1-\bar a_i),\qquad \bar a_i=\frac{1+\hat y_i+e^Y_i}{\hat Q_i-e^Q_i}$$
で定める（`gW`、`abar`）。$\bar a_i$ は、開いた対 1 つが一歩で開いていなくなる確率の上界である。

**定義**（`Good`）。長さ $i$ の履歴 $s$ が良いとは、次のすべてが成り立つことである。

1. $s$ は正当である。
2. 開いたすべての対 $uv$ で $\lvert\,\lvert X_s(u,v)\rvert-\hat x_i\rvert\le e^X_i$ かつ $\lvert\,\lvert Y_s(u,v)\rvert-\hat y_i\rvert\le e^Y_i$。
3. すべての頂点の次数が $D=N^{51/100}$ 以下。
4. 異なる 2 頂点の余次数がすべて $Z=N^{1/40}$ 以下。
5. すべての $c$ で $\lvert W_c\cap O(s)\rvert\ge\tfrac m2\,g_i$。

**補題 8**（`Good.Q_bound`）。過去のすべての時点で良い履歴では、$\lvert\,\lvert O(s)\rvert-\hat Q_i\rvert\le e^Q_i$ が成り立つ。

**証明**。(5.1) より $Q_{i+1}=Q_i-1-\lvert Y(e)\rvert$ で、$e$ は開いているので $\lvert\,\lvert Y(e)\rvert-\hat y_i\rvert\le e^Y_i$。$e^Q_{i+1}=e^Q_i+e^Y_i$ と合わせて帰納法。∎

つまり $Q$ には確率的な議論が要らない。

## 8. ポテンシャル

### 8.1 指数モーメントの一歩補題（`MartRealPart`）

**補題 9**（`sum_exp_le`）。有限集合 $O$ 上の実数 $z_e$ が $\sum_{e\in O}z_e\le 0$、$\sum_{e\in O}z_e^2\le\lvert O\rvert V$ を満たし、$T\subseteq O$ 上で $z_e\le 1$ なら
$$\sum_{e\in T}\exp(z_e)\le\lvert O\rvert\exp(V).$$

$z\le 1$ で $e^z\le 1+z+z^2$ であることによる。$z_e\le B$ しか分からないときは $V$ を $e^BV$ に替えた形が成り立つ（`sum_exp_le'`）。

### 8.2 $X$ と $Y$ の偏差（`MartPart`、`CausesPart`）

順序対 $(u,v)$ ごとに、4 つの偏差を考える。たとえば $X$ の上側は
$$U^{X+}(s)=\lvert X_s(u,v)\rvert-\hat x_i-\bigl(e^X_i-e^X_0\bigr)$$
である（`UXu`。下側 `UXd` と $Y$ の `UYu`、`UYd` も同様）。ポテンシャルは
$$\Psi(s)=\mathbf 1[uv\ \text{が}\ s\ \text{で開いている}]\cdot\exp\bigl(\lambda\,U(s)-\lambda^2v\,i\bigr)$$
とする（`pairPot`）。

- **優マルチンゲール性**（`GoodAt.exp_X_up` など、`super_Xu` など）。$z_e=\lambda\bigl(\Delta_e X+\hat x(2+2\hat y)/\hat Q-D^X\bigr)$ と置く。(5.2) と良さの条件から $\sum_e z_e\le 0$ が出る（`xdrift_up`）。二次モーメントは、一歩の変化が $2+2D$ 以下であることと (5.2) から抑える（`GoodAt.X_var`）。あとは補題 9 である。$uv$ が開いていなくなれば $\Psi=0$ になるので、不等式は保たれる。$Y$ では (5.3)、(5.4) を使う。
- **失敗の検出**（`pairPot_ge`）。$uv$ が開いていて $\lvert X\rvert-\hat x_i>e^X_i$ なら $U^{X+}>e^X_0$ なので、$\Psi\ge\exp(\lambda e^X_0-\lambda^2vI)=\Lambda$ となる。

$Y$ の下側では $e=uv$ の選択を和から除く（そのとき $uv$ は開いていなくなる）。

### 8.3 次数と余次数（`Causes2Part`）

$$\Psi^D_u(s)=\frac{2^{\deg_s(u)}}{\rho_D^{\,i}},\qquad \Psi^Z_{uv}(s)=\frac{2^{\mathrm{cod}_s(u,v)}}{\rho_Z^{\,i}},\qquad \rho_D=1+\frac{N}{Q_{\min}},\quad \rho_Z=1+\frac{2D}{Q_{\min}}.$$

$Q_{\min}=MN^{-\gamma}/2$ は良い履歴での $Q$ の下界である。次数が変わる選び方は高々 $N$ 通りなので $\sum_e2^{\deg'}\le2^{\deg}(Q+N)\le Q\,2^{\deg}\rho_D$ となる（`sum_two_pow_nb_le`、`super_D`）。余次数も同様である（`super_Z`）。次数が $D$ を超えれば $\Psi^D\ge2^D/\rho_D^I=\Lambda_D$ である。

### 8.4 辺集合（`WCountPart`、`CausesWPart`）

対の集合 $W$ が $\lvert W\rvert=m$、$W$ での最大次数 $\Delta_W\le N^{9/10}$ を満たすとする。$W_s=\lvert W\cap O(s)\rvert$ と置き、
$$\Psi^W(s)=\exp\Bigl(\lambda_W\Bigl(m-\frac{W_s}{g_i}\Bigr)-C_W\,i\Bigr)$$
とする（`PsiW`）。

- **平均**。(5.5) と良さの条件から、一歩での $W_s$ の減少の平均は $a^{\mathrm{low}}_iW_s$ 以上 $\bar a_iW_s$ 以下である。
- **二次モーメント**（`GoodAt.sum_W_lost_sq_le`）。
$$\sum_{e\in O}(\text{減少})^2\le 3m\,(1+2D+2\Delta_WZ).$$
§5 の最後の評価と、次数・余次数の上界による二重数え上げである。ここで $H$ の最大次数の条件 $\Delta(H)\le N^{9/10}$ を使う。
- **一歩の不等式**（`bennett_step`、`super_W`）。上の二つから $\sum_e\Psi^W(e::s)\le Q\,\Psi^W(s)$。補正は $C_W=e^{B_0}\lambda_W^2v_W$ である。
- **失敗の検出**（`PsiW_ge`）。$W_s<\tfrac m2g_i$ なら $\Psi^W\ge\exp(\lambda_Wm/2-C_WI)=\Lambda_W$。

## 9. 和集合上界と仕上げ（`AssemblePart`、`BlockerPart`）

$H$ を定理 4 の仮定を満たすグラフ、$k=v(H)$、$m=e(H)$ とする。添字 $c$ は $V(H)$ から $\{1,\dots,N\}$ への単射全体を動き、$W_c$ はその像の辺集合とする。単射は高々 $N^k$ 個である。

**良い履歴の質量**（`good_mass`）。補題 5 を、すべてのポテンシャルに同時に使う。空の履歴ではどのポテンシャルも 1 以下である。閾値は $\Lambda_X,\Lambda_Y,\Lambda_D,\Lambda_Z\ge40N^2$、$\Lambda_W\ge8N^k$ を満たす（§10）。したがって
$$\sum_c\frac{\Psi_c(\emptyset)}{\Lambda_c}\le\frac{4N^2}{40N^2}+\frac{N}{40N^2}+\frac{N^2}{40N^2}+\frac{N^k}{8N^k}\le\frac{11}{40},$$
となり、$I$ 歩のあいだ良いままでいる履歴の質量は $29/40$ 以上である。

**生存確率**（`survive`）。良い履歴では、次の一歩で $W_c$ の対が選ばれる確率は
$$\frac{\lvert W_c\cap O\rvert}{Q}\ge\frac{(m/2)\,g_i}{\hat Q_i+e^Q_i}\ge\frac{m}{5M}$$
である（$g_i\ge\tfrac25(\hat Q_i+e^Q_i)/M$ を使う。`NumEdge.nS`）。帰納法により、「$I$ 歩のあいだ良く、かつ $W_c$ の対を一度も選ばない」履歴の質量は $(1-m/(5M))^I$ 以下である。

**結論**（`exists_history`、`blockerAt_of_num`）。$N^k(1-m/(5M))^I\le1/8$ なので、「良く、かつすべての $W_c$ に当たる」履歴の質量は $29/40-1/8>0$ である。そのような履歴 $t$ を取り、$C$ を $t$ の対を辺とするグラフとする。$t$ は正当なので $C$ は三角形を含まない。どの単射 $\varphi$ についても、$W_\varphi$ の対のどれかが $t$ にあるので、$C$ は $H$ をブロックする。∎

## 10. パラメータと数値（`NumDefsPart`、`NumGlobalProofPart`、`NumEdgeProofPart`）

| 記号 | 値 | 役割 |
|---|---|---|
| $\gamma$ | $1/2000$ | 歩数の上限を決める |
| $I$ | $\lfloor(\sqrt\gamma/3)N^{3/2}\sqrt{\log N}\rfloor$ | 歩数 |
| $D$、$Z$ | $N^{51/100}$、$N^{1/40}$ | 次数、余次数の上界 |
| $e^X_0$、$e^Y_0$ | $N^{17/20}$、$N^{7/20}$ | 誤差の初期値 |
| $\lambda_X$、$v_X$ | $N^{-4/5}$、$N^{1/20}$ | $X$ のポテンシャル |
| $\lambda_Y$、$v_Y$ | $N^{-3/10}$、$N^{-19/20}$ | $Y$ のポテンシャル |
| $B_0$ | $(\log N)/100$ | Bennett 型評価での指数の上界 |
| $\lambda_W$ | $B_0\cdot N/(11I)$ | 辺集合のポテンシャル |
| $v_W$ | $144\,mN^{-107/100}+800\,m^2N^{-304/100}$ | 同上、分散の上界 |
| $A$ | $1000$ | 辺密度の定数 |

数値の主張は二つの束にまとめてある。

- `NumGlobal N`（`numGlobal_eventually`）。軌道と誤差の基本的な不等式、$X$・$Y$ の一歩評価に要る不等式、$\Lambda_X,\Lambda_Y,\Lambda_D,\Lambda_Z\ge40N^2$。たとえば $\lambda_Xe^X_0=N^{1/20}$、$\lambda_X^2v_XI\to0$ なので $\Lambda_X\approx\exp(N^{1/20})$ である。
- `NumEdge A N`（`numEdge_eventually`）。$\tfrac9{10}\hat Q_i\le Mg_i\le\hat Q_i$、辺集合の分散の評価、$\Lambda_W\ge8N^k$、$N^k(1-m/(5M))^I\le1/8$。

最後の二つは、$m\ge Ak\sqrt{N\log N}$ から
$$\lambda_W\frac m4\ge2k\log N,\qquad\frac{mI}{5M}\ge2k\log N$$
が出ることによる。$A$ はここで決まる。

## 11. 文献との関係

- 下界と問題の出典は Burr–Erdős–Faudree–Rousseau–Schelp（Ars Combin. 10, 1980）である。上界 $f(n)\ll n^{3/2}\log n$ は Sudakov（SIAM J. Discrete Math. 21, 2007）の定理 1.1 から従い、`Main.lean` でも別に証明している（`f_upper_sudakov`）。Sudakov は同じ論文で $R(K_3,G)\ge c\,m^{2/3}/(\log m)^{1/3}$ を予想として述べている。定理 3 はこの予想の、$f$ に必要な範囲に当たる。
- 三角形なし過程の解析は Bohman（2009）と Bennett–Bohman（2016）による。Kim の定理 $R(3,k)\ge ck^2/\log k$（1995）は、定理 3 から系として出る（`ramsey3_lower_kim`）。この段落の書誌は記憶によるもので、このセッションでは原論文を確かめていない。
- 定理 3 と同じ結論を主張する未査読のプレプリントがある（Zenodo、DOI 10.5281/zenodo.22697303、著者名なし、AI 生成と明記）。早い段階の過程、コピーごとの片側評価、埋め込みについての和集合上界、次数分割という方針は同じである。その Lean は過程の集中評価を仮定に置いている。こちらはその部分も証明した。コードは使っていない。

既存の解析との違いは三つある。

1. 軌道を微分方程式の解ではなく、離散の再帰そのもので定める。
2. 誤差の自己修正を使わない。歩数を $\varepsilon N^{3/2}\sqrt{\log N}$ に抑え、増幅を $N^{O(\gamma)}$ に収める。
3. マルチンゲールの集中不等式の代わりに、指数ポテンシャルと「最初の失敗」の和集合上界（補題 5）を使う。確率空間を作らずに済む。

## 12. 人に確かめてほしい点

機械検証が保証するのは「`Main.lean` の定理が Lean の論理で正しい」ことだけである。次は人の目が要る。

1. **定義が問題の意味どおりか**。`f`、`IsTriangleGood`、`graphRamsey` が、原論文の $g(n)$（BEFRS80 での記号）と同じものを表しているか。$n=0,1$ などの端の扱いは漸近的な主張に影響しない。
2. **主張の読み**。`=Θ[atTop]` は Mathlib の `Asymptotics.IsTheta` で、「十分大きい $n$ で定数倍の範囲に収まる」の意味である。
3. **新規性**。上界が既知でないかどうか。文献調査は 2026-11-27 の検索の範囲に限られる（[NOTES.md](NOTES.md) の §2）。
4. **この解説と Lean の対応**。とくに §3.2 の帰着と §9 の仕上げは Lean の証明が短いので、直接読んで照合しやすい。

## 13. (ii) と (iii)：$F(n)=\Theta(n)$（`TreeEmbedPart`、`ExpanderPart`、`C5Part`、`PartIIPart`）

$F(n)$ は、「$n$ 頂点で辺数が $q$ 以下の連結グラフはすべて 3-good」となる最大の $q$ である（$q\le\binom n2$ の範囲で取る。`Erdos1182.F`）。

**定理 5**（`erdos_1182_ii`）。$F(n)=\Theta(n)$。

**定理 6**（`erdos_1182_iii`）。$F(n)/n$ は無限大に発散しない。

どちらも Formal Conjectures の `erdos_1182.parts.ii`、`erdos_1182.parts.iii` と型が完全に一致する（こちらは右辺が具体的な関数なので、そのままの形で証明できる）。既知の結果で、FC の注記によれば下界は Chvátal（1977）、線形の上界は Brandt（1996、$F(n)\le84n$）と Nikiforov–Rousseau（2009、$F(n)<50n$）による。ここでは原論文を見ずに証明を組み立てたので、定数は $513$ と粗い。

### 13.1 下界 $F(n)\ge n-1$（`tree_embeds`、`chvatal`、`F_ge_pred`）

辺数が $n-1$ 以下の連結グラフ $G$ は木である。$C$ を $2n-1$ 頂点の三角形なしグラフとする。

- $C$ に次数 $n$ 以上の頂点があれば、その近傍は $C$ の独立集合なので、補グラフに $K_n$ がある。$G$ はそこに入る。
- そうでなければ、$C$ の次数はすべて $n-1$ 以下である。頂点 $w$ と、$w$ を含む $n$ 元未満の集合 $S$ を取ると、$\lvert S\rvert+\deg_C(w)\le 2n-2<2n-1$ なので、$S$ の外に補グラフでの $w$ の隣接点がある。この性質があれば、木は葉を 1 つずつ外す帰納法で貪欲に埋め込める（`exists_embedding_of_connected_of_card_edges`）。

したがって $G$ は 3-good で、$n\ge2$ なら $F(n)\ge n-1$ である。

### 13.2 上界 $F(n)\le 513n$（$n\ge82$）（`F_le`）

3-good でない連結グラフを、辺数 $513n$ 以下で作る。

1. **疎な拡張グラフ**（`exists_sparse_expander`）。$n\ge1$ なら、辺数が $512n$ 以下で、互いに交わらない 2 つの頂点集合がどちらも $n/16$ 元以上なら必ず辺で結ばれるグラフがある。証明は数え上げである。関数 $\pi:[n]\times[512]\to[n]$ ごとに、辺 $\{u,\pi(u,j)\}$ からなるグラフを考える。$s=\lceil n/16\rceil$ 元集合の対 $(A,B)$ は高々 $4^n$ 通りで、「$A$ から $B$ への矢が 1 本もない」$\pi$ は $(n-s)^{512s}\,n^{512(n-s)}$ 個である。$16(n-s)\le15n$ と $4\cdot15^{32}<16^{32}$ から $4^n(n-s)^{512s}<n^{512s}$ が出るので、どの対についても矢がある $\pi$ が存在する。
2. **連結にする**。1 頂点を中心とする星を足す。辺は高々 $n$ 本増え、拡張性は保たれる。
3. **5 サイクルのブローアップ**（`c5Blowup`、`c5Blowup_blocks`）。$2n-1$ 頂点を 5 で割った余りで 5 つの類に分け、余りが隣り合う類の間をすべて結ぶ。このグラフ $C$ は三角形を含まない。単射 $\varphi$ に対して $X_r=\{v:\varphi(v)\equiv r \pmod 5\}$ と置くと、$\lvert X_r\rvert\le(2n+3)/5$ である。$G$ の辺が $C$ の辺に写らないとすると、余りが隣り合う $X_r$ と $X_{r+1}$ の間に $G$ の辺はないので、拡張性からどちらかは $s$ 元未満である。5 サイクルで互いに隣り合わない添字は高々 2 つなので
$$n\le 2\cdot\frac{2n+3}{5}+3(s-1),\qquad\text{すなわち}\quad n+9\le15s$$
となる。$s=\lceil n/16\rceil$、$n\ge82$ ではこれは成り立たない。

よって、このグラフはどの単射でも $C$ にブロックされ、3-good でない。$F(n)$ はその辺数より小さいので、$F(n)\le513n$ である。

### 13.3 まとめ

$n-1\le F(n)\le513n$ から定理 5 が出る。定理 6 は上界からすぐに従う。FC の変種のうち `chvatal` と `F_ge_pred` も同じ型で証明した。`brandt`（$F(n)\le84n$）や `nikiforov_rousseau`（$F(n)<50n$）は、定数が届かないので証明していない。

## 付録：Lean との対応

| 内容 | 節 | 主な名前 |
|---|---|---|
| $R(K_3,G)$ と $f$ の基本 | `BasicPart` | `mem_ramseySet_iff`、`f_le_of_forall_exists`、`le_f_of_embeds` |
| 独立集合の評価 | `ShearerPart` | `exists_indepSet_of_cliqueFree` |
| 下界 | `LowerPart` | `star_embeds`、`ramsey3_of_log`、`f_lower` |
| Sudakov の上界 | `UpperPart` | `exists_triangleFree_hitting`、`f_upper_sudakov` |
| 過程と主補題 | `ProcPart` | `Op`、`openSet`、`massFrom`、`massFrom_goodAll_ge` |
| 一歩の等式 | `StepPart` | `card_openSet_insert`、`sum_Xset_removed`、`sum_Yset_gained`、`sum_Yset_lost`、`sum_W_lost` |
| 実数の不等式 | `MartRealPart` | `sum_exp_le`、`bennett_step`、`xdrift_up`、`ydrift_up` |
| 一歩の優マルチンゲール評価 | `MartPart` | `GoodAt`、`GoodAt.exp_X_up`、`GoodAt.exp_Y_down`、`GoodAt.Q_step` |
| 軌道と誤差 | `TrajPart` | `traj`、`err`、`horizon`、`traj_facts`、`err_facts` |
| 辺集合の二次モーメント | `WCountPart` | `GoodAt.sum_W_lost_sq_le`、`degW_map_le` |
| 良い履歴 | `GlobalPart` | `Good`、`gW`、`Good.Q_bound` |
| ポテンシャル | `CausesPart`、`Causes2Part`、`CausesWPart` | `pairPot`、`super_Xu`、`PsiD`、`PsiZ`、`PsiW`、`super_W` |
| 数値 | `NumDefsPart`、`NumGlobalProofPart`、`NumEdgeProofPart` | `NumGlobal`、`NumEdge`、`numGlobal_eventually`、`numEdge_eventually` |
| 帰着 | `ReductionPart` | `BlockerAt`、`BlockerStatement`、`f_isBigO_of_blocker` |
| 仕上げ | `AssemblePart`、`BlockerPart`、`FinalPart` | `good_mass`、`survive`、`exists_history`、`blockerAt_of_num`、`blockerStatement`、`erdos_1182_i` |
| 木の埋め込み | `TreeEmbedPart` | `exists_embedding_of_connected_of_card_edges` |
| 疎な拡張グラフ | `ExpanderPart` | `exists_sparse_expander` |
| 5 サイクルのブローアップ | `C5Part` | `c5Blowup`、`c5Blowup_cliqueFree`、`c5Blowup_blocks` |
| (ii) と (iii) | `PartIIPart` | `tree_embeds`、`chvatal`、`F_ge_pred`、`F_le`、`erdos_1182_ii`、`erdos_1182_iii` |
