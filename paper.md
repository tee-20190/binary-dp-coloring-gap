# The gap above the first-moment bound for binary DP-colouring

Thomas Shanahan · [ORCID 0009-0002-8914-5603](https://orcid.org/0009-0002-8914-5603)

AI systems contributed to the mathematics, writing, verification programs and Lean proofs. The manuscript awaits independent human review.

## Abstract

Let $\widetilde{m}_2(k)$ be the minimum number of edges of a $k$-uniform hypergraph without repeated edges that fails to be $2$-DP-colourable. We prove that for every even $k \ge 4$,
$$
  \widetilde{m}_2(k) - 2^{k-1} \ \ge\ \max\big\{2,\, c k^{1/3}\big\}
$$
with an absolute constant $c > 0$, together with the exact value $\widetilde{m}_2(4) = 10$. Bernshteyn and Kostochka [BK] conjectured in their abstract that the difference $\widetilde{m}_2(k) - 2^{k-1}$ can be arbitrarily large and asked in Problem 1.19 whether this excess can reach $2$ and whether its limit superior is infinite. Our main theorem proves their conjecture and settles both remaining parts of Problem 1.19 affirmatively (the first part, concerning odd uniformities, was settled negatively by Potapov [P], who proved $\widetilde{m}_2(k) = 2^{k-1}$ for every odd $k \ge 3$). Consequently, the already known parity separation between even uniformities (excess at least $1$ by [BK, Theorem 1.18]) and odd uniformities (excess $0$ by [P]) becomes unbounded—and is at least $2$ from $k = 4$ onward—while [BK, Theorem 1.17] bounds the excess from above by $2^{\lfloor k/2 \rfloor}$. We also prove an analogous additive gap $2^k + \max\{2, c k^{1/3}\}$ for unsatisfiable Boolean $k$-CNFs on pairwise distinct variable sets, improving [BK, Theorem 1.23], and determine the exact value $\widetilde{m}_2'(2) = 6$ at $k = 2$ by matching [BK, Theorem 1.24].

The core estimate is a sparsity theorem at the highest Hamming weight in the support of an integer-valued positive definite function on the binary cube. Building on Sanders's quantitative continuity argument [S2, Proposition 2.3]—which already bounds each inner step's codimension by captured spectral mass through a dyadic decomposition—we prove a grouped idempotent decomposition by charging codimension linearly to captured spectral mass and summing the logarithmic costs across the outer iteration, avoiding the factor-$s$ loss from multiplying a single-step bound by the number of steps. The $k^{1/3}$ rate uses the polynomial Freiman–Ruzsa theorem in characteristic two [GGMT]. A completely elementary variant using Petridis–Ruzsa covering avoids [GGMT] altogether and already yields $\widetilde{m}_2(k) - 2^{k-1} = \Omega(\log k)$ for even $k$, giving a self-contained proof of Bernshteyn and Kostochka's conjecture. Two further ingredients are a rigidity estimate for affine subspaces inside Hamming balls and a Chebyshev-polynomial positivity obstruction on linear subspaces containing many disjoint duplicate coordinate pairs. The lower bounds, both exact values and the elementary variant are formalized in Lean 4, where the polynomial Freiman–Ruzsa theorem is supplied by the published formalization `teorth/pfr`.

---

## 1. The result and its scope

Throughout, $\log$ denotes the natural logarithm and $\log_2$ the base-two logarithm. Each vertex of a finite hypergraph has its own two colours, labelled $0, 1$. A DP-constraint (correspondence constraint) at an edge is a matching of forbidden binary words on that edge, meaning that distinct forbidden words on the edge differ in every position. Any such matching can therefore be completed to a pair of antipodal words without making the constraint weaker. A hypergraph is $2$-DP-colourable if every such system admits a vertex colouring avoiding every forbidden word. The edges in this paper are distinct $k$-sets (no repeated edges), with no restriction on pairwise intersections.

**Theorem 1.** *For every even $k \ge 2$, writing $s = \widetilde{m}_2(k) - 2^{k-1}$, one has*
$$
  s \ge 1, \qquad k \le C s^3. \tag{1}
$$
*Here and below $C$ denotes an absolute positive constant, not necessarily the same on each occurrence. The same conclusions apply to the excess $s = m - 2^{k-1}$ of any non-$2$-DP-colourable $k$-uniform hypergraph with $m$ distinct edges. Combined with Theorem 7 below, one has $\widetilde{m}_2(k) \ge 2^{k-1} + \max\{2, c k^{1/3}\}$ for every even $k \ge 4$ with an absolute constant $c > 0$.*

Bernshteyn and Kostochka [BK] established the first-moment lower bound $\widetilde{m}_2(k) \ge 2^{k-1}$, the improved lower bound $\widetilde{m}_2(k) \ge 2^{k-1} + 1$ for every even $k \ge 2$ [BK, Theorem 1.18], and the general upper bound
$$
  \widetilde{m}_2(k) \le 2^{k-1} + 2^{\lfloor k/2 \rfloor} = (1 + o(1)) 2^{k-1}
$$
for all $k \ge 1$ [BK, Theorem 1.17] (all theorem, problem, and equation numbers from [BK] are verified against the revised preprint `arXiv:1807.08178v4`). In their abstract, Bernshteyn and Kostochka explicitly stated: *"we conjecture that the difference $\widetilde{m}_2(r) - 2^{r-1}$ can be arbitrarily large."* In [BK, Problem 1.19], they posed three specific questions: (i) whether $\widetilde{m}_2(k) \ge 2^{k-1} + 1$ for any odd $k \ge 1$; (ii) whether $\widetilde{m}_2(k) \ge 2^{k-1} + 2$ for any $k \ge 1$; and (iii) whether $\limsup_{k \to \infty} (\widetilde{m}_2(k) - 2^{k-1}) = \infty$.

Potapov [P] settled part (i) negatively by proving that $\widetilde{m}_2(k) = 2^{k-1}$ for every odd $k \ge 3$ (and at $k = 1$, a single forbidden pair on one vertex gives $\widetilde{m}_2(1) = 1$). Together with [BK, Theorem 1.18], this already separated even from odd uniformities by at least one edge. Theorem 1 and Theorem 7 prove Bernshteyn and Kostochka's unbounded-gap conjecture and settle both remaining parts (ii) and (iii) of Problem 1.19 affirmatively, showing that the parity separation becomes unbounded—diverging at least as $c k^{1/3}$ along the entire even subsequence, and already at least $2$ for every even $k \ge 4$. Coupled with [BK, Theorem 1.17], the true excess $\widetilde{m}_2(k) - 2^{k-1}$ for even $k \ge 4$ now lies between $\max\{2, c k^{1/3}\}$ and $2^{k/2}$. At $k = 2$, the three edges of a triangle with constant forbidden words attain $\widetilde{m}_2(2) = 3$. At $k = 4$, Theorem 7 establishes the exact value $\widetilde{m}_2(4) = 10$. For completeness, $\widetilde{m}_2(k)$ exists for every $k \ge 2$ because the complete $k$-uniform hypergraph on $2k - 1$ vertices is not even ordinarily $2$-colourable.

We also study the closely related unary parameter $\widetilde{m}_2'(k)$ of [BK, Definition 1.22], defined as the minimum number of clauses in an unsatisfiable Boolean $k$-CNF ($k \ge 2$) in which each clause uses $k$ distinct variables and no two clauses share the same variable set. Bernshteyn and Kostochka proved $2^k + 1 \le \widetilde{m}_2'(k) \le 2^k + 2^{\lceil k/2 \rceil}$ for all $k \ge 2$ [BK, Theorems 1.23 and 1.24]. Corollary 8 strengthens the lower bound to $2^k + \max\{2, c k^{1/3}\}$ for every $k \ge 2$ of either parity—placing the true unary excess between $\Omega(k^{1/3})$ and $2^{\lceil k/2 \rceil}$—and yields the exact value $\widetilde{m}_2'(2) = 6$.

To the best of our knowledge, no prior work proves Bernshteyn and Kostochka's unbounded-gap conjecture, establishes excess at least $2$ for even uniformities, determines $\widetilde{m}_2(4) = 10$, or obtains a growing additive excess above $2^k + 1$ for distinct-support $k$-CNFs.

In the hypercube formulation, a forbidden pair on a $k$-set covers two antipodal subcubes (faces) of codimension $k$, and distinctness of edges means that each $k$-coordinate direction may be used at most once as a pair. Our lower bound governs complete covers of $\{0, 1\}^N$ by such pairs. Allowing repeated directions would permit all $2^{k-1}$ antipodal pairs on the same $k$ coordinates at any parity. Finally, the gap is purely additive and does not yield a growing multiplicative improvement for ordinary hypergraph $2$-colouring (Property B).

---

## 2. Fourier reduction

Identify subsets of $[N]$ with vectors in $G = \mathbb{F}_2^N$. Use normalized Fourier coefficients
$$
  \widehat{g}(y) = \mathbb{E}_x\, g(x)(-1)^{x \cdot y},
$$
where $\mathbb{E}_x$ denotes expectation over uniform $x \in G$. Write $|x|$ for the Hamming weight of $x$ and $B_k = \{x \in G : |x| \le k\}$ for the Hamming ball of radius $k$. Call a function $f : G \to \mathbb{R}$ *positive definite* when $\widehat{f} \ge 0$. Equivalently, by Fourier inversion, $f(x) = \sum_y p(y)(-1)^{x \cdot y}$ for nonnegative masses $p(y) = \widehat{f}(y)$, whose total sum is $\sum_y p(y) = f(0)$.

**Theorem 2.** *Let $f : G \to \mathbb{Z}$ be positive definite and supported on $B_k$, with $s = f(0) \ge 1$. If*
$$
  \big|\{x \in G : |x| = k,\ f(x) \ne 0\}\big| \ge 2^{k-1},
$$
*then $k \le C s^3$.*

*Deduction of Theorem 1 from Theorem 2.* Take a non-$2$-DP-colourable $k$-uniform hypergraph on $N$ vertices with $m$ distinct edges, and complete every edge constraint to an antipodal pair of forbidden words. Under a uniform random assignment $x \in G$, each edge forbids $x$ with probability $2^{1-k}$, so unsatisfiability implies $m = 2^{k-1} + s$ with $s \ge 0$. Write $V(x) \ge 1$ for the number of violated edges at $x$, and define
$$
  g(x) = 2^{k-1}(V(x) - 1), \qquad f = \widehat{g}.
$$
Then $g \ge 0$, and character orthogonality gives $\widehat{f} = 2^{-N} g \ge 0$, so $f$ is positive definite. A forbidden antipodal pair $\{u, \bar{u}\}$ on an edge $E$ contributes to $f(y)$ exactly $(-1)^{u \cdot y}$ if $\operatorname{supp} y \subseteq E$ and $|y|$ is even, and $0$ otherwise: indeed, summing over the unconstrained coordinates outside $E$ annihilates any character with $\operatorname{supp} y \not\subseteq E$, while summing the two antipodes contributes $\frac{1}{2}(1 + (-1)^{|y|})(-1)^{u \cdot y}$, which cancels odd weights. Summing over all $m$ edges and subtracting $2^{k-1}$ at $y = 0$, we conclude that $f$ is integer-valued, supported on $B_k$, and satisfies $f(0) = m - 2^{k-1} = s$.

Because $k$ is even and the edges are pairwise distinct, for $|y| = k$ only the unique edge $E = \operatorname{supp} y$ (if present) contributes to $f(y)$, yielding $|f(y)| = 1$ precisely at the $m$ edges and $0$ elsewhere. In particular, $f$ is not identically zero, so positivity $\widehat{f} \ge 0$ forces $s = f(0) = \sum_y \widehat{f}(y) > 0$, hence $s \ge 1$. Since $m = 2^{k-1} + s \ge 2^{k-1}$, Theorem 2 yields $k \le C s^3$. This is precisely where even parity and distinctness of edge supports enter. $\square$

---

## 3. A grouped decomposition with a total cost

Write $\|u\|_A = \sum_\gamma |\widehat{u}(\gamma)|$ for the Fourier algebra norm of $u : G \to \mathbb{R}$. For a linear subspace $U \le G$, write $u_U(x) = \mathbb{E}_{y \in U} u(x + y)$ for the coset average of $u$ on $G/U$; on the Fourier side, $\widehat{u_U} = \widehat{u} \cdot \mathbf{1}_{U^\perp}$, so $u_U$ retains precisely the Fourier coefficients in $U^\perp$. We establish the following quantitative grouped idempotent decomposition on the binary cube.

**Proposition 3.1.** *Let $f : G \to \mathbb{Z}$ satisfy $\|f\|_A \le s$ for an integer $s \ge 1$. Then there exist subspaces $H_1, \dots, H_\ell \le G$ and integer-valued functions $z_i : G/H_i \to \mathbb{Z}$ such that*
$$
  f(x) = \sum_{i=1}^{\ell} z_i(x + H_i), \qquad
  \ell \le 2s, \qquad
  \sum_{i=1}^{\ell} \log(2 L_i) \le C s^3, \quad L_i = |\operatorname{supp} z_i| \ge 1. \tag{2}
$$

We adapt the iterative framework of Sanders [S, S2] (see also [GS, GS2]). In [S2, Proposition 2.3], Sanders already bounds the codimension at each inner refinement step in terms of captured spectral mass using a dyadic decomposition. What is new in Sections 3.3–3.4 below is twofold: we charge codimension **linearly** to the captured spectral mass (obtaining a codimension bound proportional to $\|u_U\|_A$ rather than $\|u\|_A$, with no logarithmic loss), and we **sum** the resulting logarithmic costs across the outer iteration using $\sum_i \|u_{U_i}\|_A \le s$. Multiplying a uniform single-step bound by the number of outer steps $\ell \le 2s$ would lose a factor of $s$ and give $O(s^4)$ instead of $O(s^3)$. The sole external input for the polynomial bound (2) is the polynomial Freiman–Ruzsa theorem in characteristic two [GGMT]; Section 7 gives a completely self-contained elementary replacement that yields qualitative divergence at rate $\Omega(\log k)$.

### 3.1. Energy from a short product of characters

At an outer step, let $u : G \to \mathbb{R}$ satisfy $\|u\|_A \le s$ and $\|u - u_{\mathbb{Z}}\|_\infty \le \tau \le e^{-100s}$, where $u_{\mathbb{Z}} : G \to \mathbb{Z}$ is the nearest integer function to $u$. Assume $E = \operatorname{supp} u_{\mathbb{Z}}$ is nonempty, and write $n = |E|$ in this subsection and the next. Define the normalized additive energy
$$
  \delta = n^{-3}\big|\{(a,b,c,d) \in E^4 : a + b = c + d\}\big|.
$$
For independent uniform draws $X_1, \dots, X_j$ from $E$, the probability that $X_1 + \dots + X_j \in E$ is at most $\delta$ for every odd $j \ge 3$. Indeed, writing $a_\gamma = \mathbb{E}(-1)^{\gamma \cdot X_1} \in [-1, 1]$, orthogonality gives
$$
  \Pr(X_1 + \dots + X_j \in E) = \frac{n}{|G|} \sum_\gamma a_\gamma^{j+1}.
$$
For odd $j \ge 3$, the exponent $j + 1$ is even and at least $4$, so $0 \le a_\gamma^{j+1} \le a_\gamma^4$ termwise; thus the probability is maximized at $j = 3$, where it equals $\delta$.

Set $t = 64 s^2$ and $\lambda = t^{-1/2} = (8s)^{-1}$. For any draws $X_1, \dots, X_t \in E$, put $\epsilon_i = \operatorname{sign} u(X_i) \in \{-1, 1\}$ and form the character product
$$
  P(\gamma) = \prod_{i=1}^t \big(1 + \mathrm{i}\lambda \epsilon_i (-1)^{\gamma \cdot X_i}\big).
$$
Since $|1 \pm \mathrm{i}\lambda| = (1 + \lambda^2)^{1/2} \le e^{\lambda^2/2}$, we have $|P(\gamma)| \le e^{t\lambda^2/2} = e^{1/2}$ for every $\gamma$. The imaginary part of $\sum_\gamma \widehat{u}(\gamma) P(\gamma)$ therefore has magnitude at most $\|u\|_A e^{1/2} \le s e^{1/2}$. Expanding the product and taking expectations over $X_1, \dots, X_t$, Fourier inversion converts each degree-$j$ term (with $j$ odd) into $\pm \lambda^j \epsilon_{i_1} \cdots \epsilon_{i_j} u(X_{i_1} + \dots + X_{i_j})$. The degree-one contribution is $\lambda \sum_{i=1}^t \epsilon_i u(X_i) \ge \lambda t (1 - \tau) = 8s(1 - \tau)$. For every odd $j \ge 3$, using $|u(x)| \le \|u\|_\infty \le \|u\|_A \le s$ when $x \in E$ and $|u(x)| \le \tau$ when $x \notin E$, the expected absolute value of each $j$-fold product is at most $\lambda^j (s \delta + \tau)$. Summing over all odd subsets of $[t]$ of size at least $3$ yields a total contribution of at most $(1 + \lambda)^t (s\delta + \tau) \le e^{\lambda t}(s\delta + \tau) = e^{8s}(s\delta + \tau)$. Consequently,
$$
  8s(1 - \tau) \le s e^{1/2} + e^{8s}(s\delta + \tau), \qquad \text{whence} \qquad \delta \ge e^{-10s}.
$$
Notice that the weights $\lambda^j$ control the odd products without paying an unweighted factor for every subset.

### 3.2. A dense translate

We now spell out the elementary Balog–Szemerédi–Gowers [BS, Go] small-doubling extraction. Let $D$ consist of all sums $z \in E + E$ having at least $\delta n / 2$ ordered representations in $E \times E$. Let $r(z)$ denote the number of representations of $z$ in $E \times E$. Since $\sum_z r(z)^2 = \delta n^3$ and $\sum_{z \notin D} r(z)^2 < (\delta n / 2)\sum_z r(z) = \delta n^3 / 2$, the bipartite graph on $E \times E$ consisting of pairs $(a, b)$ with $a + b \in D$ has at least $\alpha n^2$ edges for $\alpha = \delta / 2$ (as each $r(z) \le n$). Moreover, $|D| \le n^2 / (\delta n / 2) = n / \alpha$.

Call an ordered pair $(a, b) \in E \times E$ on the left *bad* if $a$ and $b$ have fewer than $\beta n$ common neighbours on the right, where $\beta = \alpha^2 / 256$. The neighbourhood $S \subseteq E$ of a uniformly random right vertex has expected size at least $\alpha n$, and the expected number of bad ordered pairs in $S \times S$ is at most $\beta n^2$. Hence there exists a neighbourhood $S$ satisfying
$$
  |S| - \frac{\alpha}{2\beta n}\,\#\{\text{bad pairs in } S \times S\} \ge \frac{\alpha n}{2}.
$$
In particular, $|S| \ge \alpha n / 2$, and the number of bad pairs in $S \times S$ is at most $\frac{2\beta n}{\alpha} |S| \le \frac{4\beta}{\alpha^2} |S|^2 = |S|^2 / 64$. Keep the elements of $S$ that have at most $|S|/4$ bad partners in $S$ (counting both orders symmetrically—equivalently, pairs $(a, b)$ bad in this undirected sense, since common neighbourhood is symmetric), forming a subset $Y \subseteq S$ with $|Y| \ge |S|/2$ (indeed at least $15|S|/16$). Every $a, b \in Y$ are joined by at least $(|S|/2)(\beta n)^2$ walks of length four in the bipartite graph: pick a middle left vertex $c \in S$ that is good for both $a$ and $b$ (at least $|S|/2$ choices), then pick a common right neighbour of $a, c$ and a common right neighbour of $c, b$ (at least $\beta n$ choices each). For fixed $a, b$, the ordered quadruple of edge sums $(d_1, d_2, d_3, d_4) \in D^4$ along the walk determines the walk uniquely and satisfies $d_1 + d_2 + d_3 + d_4 = a + b$. Choosing one representative pair $(a, b) \in Y \times Y$ for each element of $Y + Y$ yields pairwise disjoint sets of quadruples in $D^4$, so
$$
  |Y| \ge e^{-O(s)} n, \qquad
  |Y + Y| \le \frac{|D|^4}{(|S|/2)(\beta n)^2} \le e^{O(s)} |Y|.
$$

By the polynomial Freiman–Ruzsa theorem in characteristic two [GGMT, Theorem 1.2], any nonempty subset $Y \subseteq G$ with $|Y + Y| \le K |Y|$ is covered by at most $2 K^{12}$ translates of a linear subspace $V \le G$ with $|V| \le |Y|$. Choosing a translate $a + V$ containing the maximum number of elements of $Y \subseteq E$ yields
$$
  |V| \ge e^{-O(s)} |E|, \qquad
  \frac{|E \cap (a + V)|}{|V|} \ge e^{-O(s)}.
$$

### 3.3. Uniform approximation with a linear charge to captured spectral mass

Fix $p \ge 2$. We construct a subspace $U \le V$ such that
$$
  \|u - u_U\|_{L^p(a + U)} \le \frac{1}{16} \quad \text{for every } a \in G, \qquad
  \operatorname{codim}_V U \le C p s \|u_U\|_A. \tag{3}
$$
All $L^p$ norms are taken with respect to uniform probability measure on the indicated coset.

*Comparison with Sanders [S2, Proposition 2.3].* In [S2, Proposition 2.3], Sanders proves quantitative continuity on all cosets of a subspace $U \le V$ by iteratively refining $V$ and bounding each inner step's codimension through a dyadic decomposition of captured spectral mass. In that argument, each inner step bounds $\sqrt{d_r}$ against captured mass (up to a factor $\log(1/\varepsilon)$) and then bounds the sum of captured masses by the full norm $\|u\|_A$, giving $\operatorname{codim}_V U = O(p \varepsilon^{-2} \log \varepsilon^{-1})$. For our grouped decomposition (2), we instead charge codimension **linearly** to the captured spectral mass at every refinement step, without any logarithmic factor and with the final total bounded by $C p s \|u_U\|_A$ rather than $C p s^2$.

*Proof of (3).* Initialize $W = V$. As long as some coset $a + W$ violates $\|u - u_W\|_{L^p(a + W)} \le 1/16$, finite-dimensional $L^p$ duality (for real $u$) provides a real function $h : W \to \mathbb{R}$ with $\|h\|_{L^{p/(p-1)}(W)} = 1$ such that
$$
  \mathbb{E}_{w \in W} (u - u_W)(a + w) h(w) > \frac{1}{16}.
$$
For each character $\gamma \in G$, let $b_\gamma = |\widehat{h}(\gamma|_W)|$, where $\gamma|_W$ is the restriction of $\gamma$ to $W$. Since $\|h\|_{L^1(W)} \le \|h\|_{L^{p/(p-1)}(W)} = 1$, we have $0 \le b_\gamma \le 1$. By Parseval's identity on $W$ and the fact that $\widehat{u - u_W}$ vanishes on $W^\perp$,
$$
  \sum_{\gamma \notin W^\perp} |\widehat{u}(\gamma)|\, b_\gamma > \frac{1}{16}.
$$
For $t > 0$, define the captured spectral mass above threshold $t$ by
$$
  M(t) = \sum_{\substack{\gamma \notin W^\perp \\ b_\gamma \ge t}} |\widehat{u}(\gamma)|.
$$
Set $c_0 = 2^{-12}$. There exists $t \in (0, 1]$ with $M(t) \ge c_0 / (s t^2)$. Otherwise, since $M(t) \le \|u\|_A \le s$ everywhere,
$$
  \sum_{\gamma \notin W^\perp} |\widehat{u}(\gamma)|\, b_\gamma
  = \int_0^1 M(t)\,dt
  \le \int_0^\infty \min\!\left(s,\, \frac{c_0}{s t^2}\right) dt
  = 2\sqrt{c_0} = \frac{1}{32} < \frac{1}{16},
$$
a contradiction.

We claim that the set of restricted characters $\{\gamma|_W : \gamma \notin W^\perp,\ b_\gamma \ge t\}$ spans a subspace of the dual $W^*$ of dimension at most $C p / t^2$ (the moment argument underlying Chang's spectral lemma [Ch]). Indeed, let $\chi_1, \dots, \chi_l \in W^*$ be linearly independent elements of this set, and choose signs $\sigma_1, \dots, \sigma_l \in \{-1, 1\}$ aligning their pairings with $h$, so $\sigma_r \widehat{h}(\chi_r) = |\widehat{h}(\chi_r)| \ge t$. The signed sum $Z = \sum_{r=1}^l \sigma_r \chi_r$ is a sum of $l$ independent fair $\pm 1$ random variables on $W$, and Hölder's inequality gives
$$
  l t \le \mathbb{E}_{w \in W} Z(w) h(w) \le \|Z\|_{L^p(W)} \|h\|_{L^{p/(p-1)}(W)} = \|Z\|_{L^p(W)}.
$$
Put $j = \lceil p/2 \rceil \ge 1$. Expanding $\mathbb{E} Z^{2j}$, a monomial $\chi_{r_1} \cdots \chi_{r_{2j}}$ has nonzero expectation on $W$ only if every index appears an even number of times; pairing indices in each nonvanishing term shows $\mathbb{E} Z^{2j} \le (2j)^j l^j$. Hence $\|Z\|_{L^p(W)} \le (\mathbb{E} Z^{2j})^{1/(2j)} \le \sqrt{2j l}$, which gives $l t \le \sqrt{2j l}$ and therefore $l \le 2j / t^2 \le 2p / t^2$.

Intersect $W$ with the kernels of these restricted characters to form $W' \le W$. The codimension step satisfies
$$
  \operatorname{codim}_W W' \le \frac{2p}{t^2} \le \frac{2}{c_0}\, p s\, M(t),
$$
while every character $\gamma \notin W^\perp$ with $b_\gamma \ge t$ now lies in $(W')^\perp \setminus W^\perp$, so the spectral mass captured in $(W')^\perp \setminus W^\perp$ is at least $M(t) > 0$. In particular, $W'$ is a proper subspace of $W$. Repeating this refinement terminates in finitely many steps at a subspace $U \le V$ satisfying the uniform $L^p$ bound in (3). Because the annuli $(W')^\perp \setminus W^\perp$ across steps are pairwise disjoint and all contained in $U^\perp$, summing the captured masses yields $\sum M(t) \le \sum_{\gamma \in U^\perp} |\widehat{u}(\gamma)| = \|u_U\|_A$, proving (3). $\square$

### 3.4. Iteration

Choose $p = C_1 s$ with a sufficiently large absolute constant $C_1$ (for instance, $C_1 = 75$ suffices for the error recursion below, and larger $C_1$ handles the implicit BSG/PFR constant in $|E \cap (a+V)|/|V| \ge e^{-O(s)}$). Write $m = \|u_U\|_A$. Combining Section 3.2 with (3),
$$
  |U| = |V|\, 2^{-\operatorname{codim}_V U} \ge |E|\,\exp\!\big(-O(s + p s m)\big).
$$
By averaging over the cosets of $U$ contained in $a + V$, some translate of $U$ inherits relative $E$-density at least $e^{-O(s)}$. On every translate $x + U$, the triangle inequality gives
$$
  \|u_{\mathbb{Z}} - u_U\|_{L^p(x + U)}
  \le \|u_{\mathbb{Z}} - u\|_\infty + \|u - u_U\|_{L^p(x + U)}
  \le \tau + \frac{1}{16} \le \frac{1}{8}.
$$
Since $u_{\mathbb{Z}}$ is integer-valued and $u_U$ is constant on $x + U$, the constant $u_U(x)$ must lie within $1/8$ of an integer. Define the integer-valued function $v = (u_U)_{\mathbb{Z}}$ on $G/U$. Then $\|u_{\mathbb{Z}} - v\|_{L^p(x + U)} \le 1/4$ on every translate $x + U$, so by Markov's inequality the fraction of points in $x + U$ where $u_{\mathbb{Z}}$ and $v$ differ is at most $4^{-p}$.

On the high-density translate of $U$, we have $4^{-p} < e^{-O(s)}$ for sufficiently large $C_1$, which forces $v$ to be nonzero there; hence $\|u_U\|_\infty \ge 7/8$, and in particular $m = \|u_U\|_A \ge 7/8$. Moreover, taking expectations on each translate $x + U$ and using $|u_{\mathbb{Z}} - v| \le \|u_{\mathbb{Z}}\|_\infty + \|v\|_\infty \le 2s + 2$ yields
$$
  \|u_U - v\|_\infty \le \tau + (2s + 2) 4^{-p}.
$$
On every translate where $v \ne 0$, at least $1 - 4^{-p} \ge 1/2$ of the points lie in $E$, so $v$ is supported on $L = |\operatorname{supp} v| \le 2 |E| / |U|$ translates of $U$, giving $\log(2L) = O(s + p s m)$.

Now replace $u$ by $u' = u - u_U$. Its nearest-integer candidate $u_{\mathbb{Z}} - v$ satisfies
$$
  \|u' - (u_{\mathbb{Z}} - v)\|_\infty \le 2\tau + (2s + 2) 4^{-p},
$$
and because $\widehat{u'}$ and $\widehat{u_U}$ have disjoint supports ($G \setminus U^\perp$ and $U^\perp$, respectively), the spectral norm drops by exactly $m$:
$$
  \|u'\|_A = \|u\|_A - m.
$$
Starting from $u^{(0)} = f$ (with $\tau_0 = 0$), each step removes at least $7/8$ from $\|u\|_A$, so the outer iteration terminates after $\ell \le \lfloor 8s/7 \rfloor \le 2s$ steps. After $r \le 2s$ steps, the accumulated supremum error satisfies $\tau_r \le (2^r - 1)(2s + 2)4^{-p} \le 2^{2s}(2s + 2)4^{-C_1 s} \le e^{-100s}$ for $C_1 \ge 75$, justifying the nearest-integer recursion inductively. At termination the integer remainder is identically zero, so telescoping gives $f(x) = \sum_{i=1}^\ell z_i(x + H_i)$ with $z_i = v_i$, $H_i = U_i$, and $\ell \le 2s$. Finally, because the spectral drops satisfy $\sum_{i=1}^\ell m_i \le s$, the **total** logarithmic cost is
$$
  \sum_{i=1}^{\ell} \log(2 L_i)
  = O\!\left(\sum_{i=1}^{\ell} (s + p s m_i)\right)
  = O(s^2 + p s^2) = O(s^3).
$$
This proves Proposition 3.1. $\square$

### 3.5. Extraction

**Lemma 3.** *Suppose $f$ has a representation (2). For every nonempty $T \subseteq \{x \in G : f(x) \ne 0\}$, there exists an affine subspace $A \subseteq G$ on which $f$ is a nonzero constant and*
$$
  |A \cap T| \ \ge\ |T| \prod_{i=1}^{\ell} (L_i + 1)^{-1} 2^{-(b_i + 1)},
  \qquad b_i = \lceil \log_2(4 L_i) \rceil. \tag{4}
$$

*Proof.* For each $i \in \{1, \dots, \ell\}$ and each $x \in T$, record the coset $x + H_i$ if it belongs to $\operatorname{supp} z_i$, and a single blank symbol otherwise. There are at most $\prod_{i=1}^\ell (L_i + 1)$ possible records, so by the pigeonhole principle some record occurs on a subset $T_0 \subseteq T$ of size at least $|T| / \prod_{i=1}^\ell (L_i + 1)$. Pick a basepoint $a \in T_0$, and impose all recorded nonblank coset equations $x + H_i = a + H_i$.

For every index $i$ whose record is blank, choose independently a uniformly random linear map $P_i : G/H_i \to \mathbb{F}_2^{b_i}$ (i.e., with independent uniform rows in $(G/H_i)^*$) and impose the affine equation
$$
  P_i(x - a + H_i) = 0.
$$
Say that $P_i$ *succeeds* if $P_i(u - (a + H_i)) \ne 0$ for every $u \in \operatorname{supp} z_i$. Fix any $x \in T_0$. At a blank index $i$, the event $P_i(x - a + H_i) = 0$ (retention of $x$) occurs with probability $2^{-b_i}$ if $x - a \notin H_i$, and with probability $1 \ge 2^{-b_i}$ if $x - a \in H_i$ (in particular when $x = a$). Conditional on retention of $x$, consider any shifted forbidden class $w = u - (a + H_i)$ with $u \in \operatorname{supp} z_i$. Because $a$ and $x$ both have blank records at index $i$, we have $w \ne 0$ and $w \ne x - a + H_i$. Over $\mathbb{F}_2$, the only vectors in $\operatorname{span}(x - a + H_i)$ are $0$ and $x - a + H_i$, so $w$ lies outside this span; hence $P_i(w)$ remains uniformly distributed in $\mathbb{F}_2^{b_i}$ conditional on $P_i(x - a + H_i) = 0$. By a union bound over the $L_i$ elements of $\operatorname{supp} z_i$, joint retention of $x$ and success of $P_i$ occurs with probability at least
$$
  2^{-b_i}\big(1 - L_i 2^{-b_i}\big) \ge 2^{-b_i} \cdot \frac{3}{4} \ge 2^{-(b_i + 1)}.
$$
By independence across blank indices, the expected number of retained points of $T_0$ on the event that all blank maps $P_i$ succeed (counting $0$ whenever any map fails) is at least the right-hand side of (4). Hence there exists a deterministic choice of maps $\{P_i\}$ where all blank maps succeed and the resulting affine intersection $A$ satisfies (4). On $A$, every nonblank coordinate is fixed to $a + H_i$ and every blank coordinate avoids $\operatorname{supp} z_i$, so $f$ is identically equal to $f(a) \ne 0$ on $A$. $\square$

---

## 4. Rigidity of a large top layer

The next estimate depends solely on the Hamming geometry of the binary cube.

**Lemma 4.** *Let $A = a + H \subseteq B_k$ be an affine subspace containing at least $2^{k - D}$ points of Hamming weight $k$, where $D \ge 1$. Then $H$ admits a linear parameterization by $n$ bits with $k - D \le n \le k$ such that for at least $k - 1300 D$ of the parameter bits, there exist two distinct output coordinates equal to that bit, with the pairs pairwise disjoint.*

*Proof.* Set $n = \dim H$. By Gaussian elimination, select $n$ coordinates on which projection of $H$ is bijective. Placing these coordinates first and translating the parameter $u \in \mathbb{F}_2^n$ so that the first $n$ coordinates of $a$ are all ones yields the affine parameterization
$$
  A = \{(\mathbf{1} + u,\ b + T u) : u \in \mathbb{F}_2^n\},
$$
where $T$ is a linear map over $\mathbb{F}_2$. Since $|A| = 2^n \ge 2^{k-D}$, we have $n \ge k - D$; taking $u = 0$ gives $|\mathbf{1}| + |b| \le k$, so $n \le k$. Write $d = k - n$, whence $0 \le d \le D$. Because $|\mathbf{1} + u| = n - |u|$, the ball containment $A \subseteq B_k$ is equivalent to
$$
  |b + T u| \le |u| + d \quad (\forall u \in \mathbb{F}_2^n), \qquad |b| \le d. \tag{5}
$$
Let $r$ be the number of nonzero rows of $T$, set $h = n - r$, and let $j$ be the number of rows of $T$ of Hamming weight at least $2$.

First, take $u \in \mathbb{F}_2^n$ with independent coordinates $\Pr(u_i = 1) = 1/4$. For a row of weight $w > 0$, each bit contributes $\mathbb{E}(-1)^{u_i} = 1/2$, so after adding its offset bit the row outputs $1$ with probability $(1 \pm 2^{-w})/2 \ge (1 - 2^{-w})/2$: at least $1/4$ if $w = 1$ and at least $3/8$ if $w \ge 2$. Taking expectations in (5) gives
$$
  \frac{r}{4} + \frac{j}{8} \le \frac{n}{4} + d, \qquad \text{whence} \qquad j \le 2h + 8d.
$$
Among the $r - j$ rows of weight $1$, at most $|b| \le d$ have a nonzero offset, leaving at least $r - j - d$ singleton rows with zero offset. Let $M$ count the number of distinct input bits represented by such zero-offset singleton rows. Evaluating (5) at the vector $u$ with ones precisely on those $M$ input positions shows that the total number of zero-offset singleton rows is at most $M + d$, so their multiplicity in excess of $M$ is at most $d$. Consequently,
$$
  M \ge r - j - 2d \ge n - 3h - 10d. \tag{6}
$$
For each of these $M$ input bits, the chosen zero-offset singleton row and the corresponding systematic coordinate form a complementary pair on $A$ and hence a duplicate pair on $H$, and all $M$ pairs are disjoint.

Next, to control linear dependencies among the rows of $T$, let $t = \operatorname{rank}(T)$ and choose $t$ linearly independent columns forming a basis of the column space. Putting independent fair bits on these $t$ columns and zeros elsewhere makes $Tu$ uniform on $\operatorname{im}(T)$, so every nonzero row of $T$ outputs a fair bit even after adding its offset. Taking expectations in (5) yields $r/2 \le t/2 + d$, so $r - t \le 2d$: at most $2d$ nonzero rows need to be deleted from $T$ to leave the remaining nonzero rows linearly independent.

Now let $u \in \mathbb{F}_2^n$ be uniformly random. Cancel the $M$ exact pairs in (5) by deleting one identical bit from each side per pair. This leaves $P = n - M$ remaining input positions and $Q = r - M = P - h$ remaining nonzero rows (still evaluated on all $n$ input bits). Deleting some $e$ of these remaining nonzero rows, with $0 \le e \le 2d$, leaves $Q - e$ linearly independent rows. Let $X$ count the ones among the $P$ remaining input positions and let $Y$ count the ones among the $Q - e$ selected independent rows after adding their offsets. Marginally, $X \sim \mathrm{Bin}(P, 1/2)$ and $Y \sim \mathrm{Bin}(Q - e, 1/2)$ (no joint independence between $X$ and $Y$ is assumed). At any point of $A$ of weight $k$, equality holds in (5): $|b + Tu| = |u| + d$. After cancelling the $M$ matched pairs, the $e$ omitted nonzero rows contribute at most $e$ ones and the zero rows of $T$ contribute at most $|b| \le d$ ones, so $Y + e + d \ge X + d$, i.e.,
$$
  X - Y \le e, \qquad \text{while} \qquad \mathbb{E} X - \mathbb{E} Y = \frac{P - (Q - e)}{2} = \frac{h + e}{2}.
$$
If $h > 4d$, then $(h + e)/2 - e = (h - e)/2 \ge (h - 2d)/2 > h/4$, so the event $X - Y \le e$ implies that either $X \le \mathbb{E} X - h/8$ or $Y \ge \mathbb{E} Y + h/8$. Both trial counts $P$ and $Q - e$ are at most $P = n - M \le 3h + 10d < 6h$. By the elementary fair-binomial Hoeffding bound $\Pr(Z - \mathbb{E} Z \ge u) \le \exp(-2 u^2 / l)$ for $Z \sim \mathrm{Bin}(l, 1/2)$ with $l > 0$ and $u > 0$ (and the symmetric lower-tail bound, proved via $\mathbb{E} e^{\lambda(Z - l/2)} = \cosh(\lambda/2)^l \le \exp(l\lambda^2/8)$ at $\lambda = 4u/l$; a zero trial count has no positive deviation), a union bound over the two marginals gives
$$
  \Pr\big(|(\mathbf{1}+u, b+Tu)| = k\big) \le 2\exp\!\left(-\frac{2(h/8)^2}{6h}\right) = 2\exp\!\left(-\frac{h}{192}\right).
$$
On the other hand, by hypothesis this probability is at least $2^{k - D - n} = 2^{d - D} \ge 2^{-D}$. Comparing bounds gives $h \le 192(D + 1)\log 2$ whenever $h > 4d$, and $h \le 4d \le 4D$ otherwise. Substituting into (6) with $n = k - d \ge k - D$ yields $M \ge k - 3 \cdot 192(D + 1)\log 2 - 11 D \ge k - 810 D \ge k - 1300 D$ for every $D \ge 1$. This proves Lemma 4. $\square$

---

## 5. The positivity obstruction

**Lemma 5.** *Suppose $f : G \to \mathbb{R}$ is positive definite, supported on $B_k$, with $s = f(0)$, and suppose $f$ has constant sign and constant absolute value at least $1$ on an affine subspace $a + H$. Suppose $H$ admits a linear parameterization with $M$ disjoint duplicate coordinate pairs as in Lemma 4. If $k \ge 16$ and $3k/4 \le M \le k$, then*
$$
  1 \le 2 s\, \exp\!\big(-\sqrt{k}/8\big). \tag{7}
$$

*Proof.* Write the nonnegative Fourier masses of $f$ as $p(y) = \widehat{f}(y) \ge 0$, so $f(x) = \sum_y p(y)(-1)^{x \cdot y}$ and $\sum_y p(y) = s$. Character orthogonality on $H$ yields
$$
  1 \le \big|\mathbb{E}_{h \in H} f(a + h)\big|
  = \left|\sum_{y \in H^\perp} p(y)(-1)^{a \cdot y}\right|
  \le \sum_{y \in H^\perp} p(y).
$$
Restrict the linear parameterization of $H$ to the $M$ indicated bits by setting every other parameter bit to zero, obtaining a linear map $L : \mathbb{F}_2^M \to H$. Push the masses $p(y)$ forward through the transpose $L^{\mathsf{T}} : G \to \mathbb{F}_2^M$, defining nonnegative weights $w(z) = \sum_{L^{\mathsf{T}} y = z} p(y)$ on $\mathbb{F}_2^M$. Then $\sum_z w(z) = s$ and $w(0) = \sum_{y \in (\operatorname{im} L)^\perp} p(y) \ge \sum_{y \in H^\perp} p(y) \ge 1$.

Because each of the $M$ parameter bits controls a disjoint duplicate pair of coordinates of $H$, every $x \in \mathbb{F}_2^M$ satisfies $|Lx| \ge 2|x|$. Since $\operatorname{supp} f \subseteq B_k$, it follows that
$$
  \sum_{z \in \mathbb{F}_2^M} w(z)(-1)^{x \cdot z} = f(Lx) = 0 \qquad \text{whenever } |x| > \lfloor k/2 \rfloor.
$$
Consequently, for every real polynomial $P$ of degree at most $d = M - \lfloor k/2 \rfloor - 1$,
$$
  \sum_{z \in \mathbb{F}_2^M} w(z)(-1)^{|z|} P(|z|) = 0. \tag{8}
$$
Indeed, because each bit is $z_i = (1 - (-1)^{z_i})/2$, the function $z \mapsto P(\sum_{i=1}^M z_i)$ is a linear combination of characters $(-1)^{u \cdot z}$ of weight $|u| \le d$. Multiplying by the full-parity character $(-1)^{|z|} = (-1)^{\mathbf{1} \cdot z}$ replaces each character weight $|u| \le d$ with $|\mathbf{1} + u| = M - |u| \ge M - d = \lfloor k/2 \rfloor + 1$, every one of which annihilates $w$.

Let $T_d$ be the degree-$d$ Chebyshev polynomial of the first kind, defined by $T_0(x) = 1$, $T_1(x) = x$, and $T_{i+1}(x) = 2x T_i(x) - T_{i-1}(x)$, satisfying $T_d(\cos\theta) = \cos(d\theta)$ and $T_d(\cosh\theta) = \cosh(d\theta)$. Set
$$
  P(j) = \frac{T_d\!\left(\frac{M + 1 - 2j}{M - 1}\right)}{T_d\!\left(\frac{M + 1}{M - 1}\right)}.
$$
Then $P(0) = 1$, while for every integer $1 \le j \le M$ the argument $(M + 1 - 2j)/(M - 1)$ lies in $[-1, 1]$, so $|T_d((M + 1 - 2j)/(M - 1))| \le 1$. To lower-bound the denominator, note that by the Taylor series of $\cosh$, for every $M \ge 12$,
$$
  \cosh\!\left(\frac{1}{\sqrt{M}}\right)
  = 1 + \frac{1}{2M} + \sum_{r=2}^\infty \frac{1}{(2r)!\, M^r}
  \le 1 + \frac{1}{M}
  \le \frac{M + 1}{M - 1},
$$
whence $T_d((M + 1)/(M - 1)) \ge \cosh(d / \sqrt{M}) \ge \frac{1}{2}\exp(d/\sqrt{M})$. Since $k \ge 16$ and $3k/4 \le M \le k$, we have $d = M - \lfloor k/2 \rfloor - 1 \ge k/4 - 1 \ge k/8$ and $\sqrt{M} \le \sqrt{k}$, so $d / \sqrt{M} \ge \sqrt{k}/8$. Rearranging (8) gives
$$
  1 \le w(0) = -\sum_{z \ne 0} w(z)(-1)^{|z|} P(|z|)
  \le \frac{\sum_{z \ne 0} w(z)}{T_d((M + 1)/(M - 1))}
  \le 2 s\, \exp\!\big(-\sqrt{k}/8\big),
$$
proving (7). $\square$

---

## 6. Conclusion

*Proof of Theorem 2 (and Theorem 1).* Let $T = \{x \in G : |x| = k,\ f(x) \ne 0\}$, so $|T| \ge 2^{k-1}$. Because $f$ is positive definite, $\|f\|_A = \sum_y \widehat{f}(y) = f(0) = s$. Apply Proposition 3.1 to $f$ to obtain a representation (2), and then apply Lemma 3 to $T$. This yields an affine subspace $A = a + H$ on which $f$ is a nonzero constant (hence $A \subseteq \operatorname{supp} f \subseteq B_k$, and $|f(x)| \ge 1$ on $A$ since $f$ is integer-valued) with $|A \cap T| \ge 2^{k - D}$, where
$$
  D = 1 + \sum_{i=1}^{\ell} \big(\log_2(L_i + 1) + b_i + 1\big) \le C s^3
$$
by (2) and $\ell \le 2s$. Clearly $D \ge 1$. If $k \le 5200 D$, then $k \le C s^3$ immediately. Otherwise, $k > 5200 D \ge 5200 \ge 16$, so Lemma 4 produces a linear parameterization of $H$ with $M$ disjoint duplicate coordinate pairs satisfying $M \ge k - 1300 D > 3k/4$ (and $M \le n \le k$). Lemma 5 then gives $1 \le 2s \exp(-\sqrt{k}/8)$, so $k \le 64 \log^2(2s) \le C s^3$. This proves Theorem 2, and hence Theorem 1. $\square$

---

## 7. An elementary route to divergence

To demonstrate that the qualitative resolution of Bernshteyn and Kostochka's conjecture and Problem 1.19 does not depend on [GGMT], we replace the appeal to [GGMT] in Section 3.2 with a short self-contained span bound combining Petridis's minimal-growth argument [Pe] and Ruzsa's covering lemma [Ru].

**Theorem 6.** *Without using [GGMT], for every positive definite $f : G \to \mathbb{Z}$ supported on $B_k$ with $s = f(0) \ge 1$ and $|\{x : |x| = k,\ f(x) \ne 0\}| \ge 2^{k-1}$, one has $k \le \exp(C s)$ for an absolute constant $C > 0$. In particular, for all sufficiently large even $k$,*
$$
  \widetilde{m}_2(k) - 2^{k-1} \ge c \log k.
$$

*Proof.* We show that for any nonempty subset $Y \subseteq G$ with $|Y + Y| \le K |Y|$, its linear span $V = \operatorname{span}(Y)$ satisfies
$$
  |V| \le 2^{K^4} K |Y|.
$$
Choose a nonempty subset $X \subseteq Y$ minimizing $\kappa = |X + Y|/|X| \le K$. We claim that for every finite set $C \subseteq G$, $|C + X + Y| \le \kappa |C + X|$. Indeed, enumerate $C$ and expose the translates $c + X$ one at a time. At a step adding $c + X$, let $X_0 \subseteq X$ consist of those $x \in X$ for which $c + x$ is already covered by the previous translates. The newly added points of $c + X + Y$ all lie in $(c + X + Y) \setminus (c + X_0 + Y)$, which has size at most
$$
  |X + Y| - |X_0 + Y| \le \kappa |X| - \kappa |X_0| = \kappa (|X| - |X_0|),
$$
valid both when $X_0 \ne \varnothing$ (by minimality of $\kappa$) and when $X_0 = \varnothing$ (trivially). Summing over $c \in C$ proves $|C + X + Y| \le \kappa |C + X|$. Iterating four times from $C = \{0\}$ (and writing $j Y$ for the $j$-fold sumset of $Y$) gives
$$
  |4Y| \le |X + 4Y| \le \kappa^4 |X| \le K^4 |Y|.
$$
Now choose a maximal subset $Z \subseteq 3Y$ such that the translates $\{z + Y : z \in Z\}$ are pairwise disjoint. Because $Z + Y \subseteq 4Y$, we have $|Z|\, |Y| \le |4Y| \le K^4 |Y|$, so $|Z| \le K^4$. By maximality of $Z$ inside $3Y$, every $w \in 3Y$ satisfies $(w + Y) \cap (z + Y) \ne \varnothing$ for some $z \in Z$, which in characteristic two means $w \in z + 2Y$; thus $3Y \subseteq Z + 2Y$. Since $0 \in 2Y$, the set $\operatorname{span}(Z) + 2Y$ contains $0$ and is closed under addition by $Y$ (as $\operatorname{span}(Z) + 3Y \subseteq \operatorname{span}(Z) + Z + 2Y = \operatorname{span}(Z) + 2Y$). Therefore $V = \operatorname{span}(Y) \subseteq \operatorname{span}(Z) + 2Y$, whence
$$
  |V| \le |\operatorname{span}(Z)|\, |2Y| \le 2^{|Z|} K |Y| \le 2^{K^4} K |Y|.
$$

Applying this bound in Section 3.2 with $K = e^{O(s)}$ yields a subspace $V = \operatorname{span}(Y)$ containing $Y \subseteq E$ with $|V| \ge |Y| \ge e^{-O(s)} |E|$ and relative density $|E \cap V|/|V| \ge \exp(-\exp(O(s)))$. Running Sections 3.3–3.4 with $p = \exp(C_2 s)$ for a sufficiently large absolute constant $C_2$ gives a representation (2) with $\sum_{i=1}^\ell \log(2 L_i) \le \exp(O(s))$. Sections 3.5–6 then give $k \le \exp(O(s))$, proving Theorem 6. No polynomial bound is inferred from this weaker input. $\square$

---

## 8. The first nontrivial even case and a second application

**Theorem 7.** *For every even $k \ge 4$,*
$$
  \widetilde{m}_2(k) \ge 2^{k-1} + 2, \qquad \widetilde{m}_2(4) = 10.
$$

*Proof.* Suppose for contradiction that an unsatisfiable $k$-uniform instance ($k \ge 4$ even) has excess $s = 1$ in Section 2. Then $p(y) = \widehat{f}(y)$ is a probability distribution on $G$, and $f(x) = \mathbb{E}_{y \sim p}(-1)^{x \cdot y}$ is the expectation of a $\pm 1$-valued sign. Because $f$ is integer-valued, $|f(x)| \in \{0, 1\}$, and $f(x) \ne 0$ if and only if $(-1)^{x \cdot y}$ is constant on $\operatorname{supp} p$. Therefore $H = \operatorname{supp} f$ is a linear subspace of $G$. Pick any $y_0 \in \operatorname{supp} p$; then $f(x) = (-1)^{x \cdot y_0}$ for all $x \in H$. Flipping the names of the two colours at every vertex in $\operatorname{supp} y_0$ translates the violation function $V$ by $y_0$ and multiplies $f(x)$ by $(-1)^{x \cdot y_0}$, so we may assume without loss of generality that $f = \mathbf{1}_H$.

Every vector in $H = \operatorname{supp} f$ has even Hamming weight (from Section 2), $H \subseteq B_k$, and $H$ contains $2^{k-1} + 1$ vectors of weight $k$. Since $2^{k-1} + 1 > 2^{k-1}$, we have $\dim H \ge k$; on the other hand, projecting onto $\dim H$ free coordinates as in Section 4 shows $\dim H \le k$, so $\dim H = k$. Write $H$ in systematic form $H = \{(u, Tu) : u \in \mathbb{F}_2^k\}$ on $k$ free coordinates. Because $|(\mathbf{1}, T\mathbf{1})| \le k$, we have $T\mathbf{1} = 0$. Testing $\mathbf{1} + e_i$ (turning off one free bit) gives $|(\mathbf{1} + e_i, T e_i)| = k - 1 + |T e_i| \le k$, so each column $T e_i$ has weight at most $1$; by evenness of $H$, every column of $T$ has weight *precisely* $1$.

Hence the nonzero rows of $T$ partition the $k$ free coordinates into disjoint groups of sizes $a_1, \dots, a_q$. Since $T\mathbf{1} = 0$, every group size $a_i$ is positive and even. Within group $i$ together with its single parity row, the contribution to the Hamming weight of $(u, Tu)$ is at most $a_i$, and equals $a_i$ precisely when the $a_i$ free bits of group $i$ contain either zero or one $0$ (giving $a_i + 1$ choices). The total number of weight-$k$ vectors in $H$ is therefore
$$
  \prod_{i=1}^q (a_i + 1) \le 3^{k/2},
$$
because $2j + 1 \le 3^j$ for every integer $j \ge 1$ (applied to $a_i = 2j_i$ with $\sum_i j_i = k/2$). For even $k \ge 6$, we have $3^{k/2} < 2^{k-1} + 1$ (indeed $3^3 = 27 < 33$ at $k = 6$, and increasing $k$ by $2$ multiplies the left side by $3$ and the right side by nearly $4$), contradicting the presence of $2^{k-1} + 1$ top-weight vectors.

At $k = 4$, obtaining $2^{4-1} + 1 = 9$ weight-$4$ vectors requires equality in $\prod_i (a_i + 1) \le 3^2$, which forces $q = 2$ and group sizes $(a_1, a_2) = (2, 2)$. Dropping identically zero coordinates, $H$ is the direct product of the even-weight subspaces on two disjoint vertex triples $A = \{0, 1, 2\}$ and $B = \{3, 4, 5\}$. Every one of the nine edges consists of a pair from $A$ and a pair from $B$. Index this $3 \times 3$ array of edges by the omitted vertices $(i, j) \in A \times B$.

Write the forbidden word $u$ of edge $(i, j)$ using $\pm 1$ signs $s_x = (-1)^{u_x}$. Because $f(y) = +1$ at every weight-$4$ vector $y \in H$, the product of the four signs on edge $(i, j)$ is $+1$; thus the sign product of the pair in $A$ equals the sign product of the pair in $B$. Call this common pair-product $c_{i,j} \in \{-1, 1\}$. For each pair in $A$ (i.e., each fixed row $i$), the corresponding weight-$2$ Fourier coefficient of $f = \mathbf{1}_H$ equals $+1$, so $\sum_j c_{i,j} = 1$; similarly, each column satisfies $\sum_i c_{i,j} = 1$. Hence each row and each column contains exactly one $-1$ and two $+1$'s. Permuting the vertex labels inside $A$ and inside $B$, we may assume that $c_{i,j} = -1$ precisely on the diagonal $i = j$.

Thus in every off-diagonal cell $(i, j)$ ($i \ne j$), each pair has equal signs (both $+1$ or both $-1$), while in every diagonal cell $(i, i)$, each pair has opposite signs (one $+1$ and one $-1$). Let $V \in \mathbb{R}^{3 \times 3}$ have columns equal to the indicator vectors of the three pairs in $A$ (ordered by the omitted vertex), so $V = J - I$, where $J$ is the all-ones matrix. Let $W \in \mathbb{R}^{3 \times 3}$ have the same supports as $V$ with one $+1$ and one $-1$ in each column, using the same orientation convention in both triples $A$ and $B$. For each mixed pair $\{x, y\}$ with $x \in A$ and $y \in B$, the weight-$2$ vector $\{x, y\}$ does not lie in $H$, so its Fourier coefficient $f(\{x, y\})$ vanishes. Computing all nine mixed weight-$2$ Fourier coefficients simultaneously as a $3 \times 3$ real matrix gives
$$
  V C V^{\mathsf{T}} + W D W^{\mathsf{T}} = 0,
$$
where $C \in \mathbb{R}^{3 \times 3}$ has zero diagonal and off-diagonal entries in $\{-1, 1\}$, and $D = \operatorname{diag}(d_1, d_2, d_3)$ has diagonal entries in $\{-1, 1\}$. Indeed, on each cell $(i, j)$ the mixed contributions form the outer product of the two signed pair vectors, which is $C_{i,j} v_i v_j^{\mathsf{T}}$ for $i \ne j$ and $d_i w_i w_i^{\mathsf{T}}$ for $i = j$. Since $V = J - I$ is invertible ($V^{-1} = \frac{1}{2}J - I$) and every column of $W$ sums to $0$ (giving $J W = 0$ and hence $V W = -W$, $V^{-1} W = -W$), multiplying on the left by $V^{-1}$ and on the right by $(V^{-1})^{\mathsf{T}}$ gives
$$
  C = -W D W^{\mathsf{T}}.
$$
However, the $a$-th diagonal entry of $W D W^{\mathsf{T}}$ equals $\sum_{i \ne a} d_i$ (as the $a$-th row of $W$ has $\pm 1$ in the two columns $i \ne a$ and $0$ in column $a$). Since $C$ has zero diagonal, we must have $d_2 + d_3 = d_1 + d_3 = d_1 + d_2 = 0$, forcing $d_1 = d_2 = d_3 = 0$, contradicting $d_i \in \{-1, 1\}$. Thus $\widetilde{m}_2(4) \ge 10$.

For the upper bound $\widetilde{m}_2(4) \le 10$, we recall the ten-edge construction of [BK, Section 2.1]. On five vertices $x_0, x_1, x_2, y, z$, define five constraints (each forbidding a word and its bitwise complement):

* on $(x_i, x_{i+1}, y, z)$ for each $i \in \mathbb{Z}/3\mathbb{Z}$, forbid $0100$ (and $1011$);
* on $(x_0, x_1, x_2, y)$, forbid $0000$ (and $1111$);
* on $(x_0, x_1, x_2, z)$, forbid $1110$ (and $0001$).

Suppose a valid assignment had $y = z$. By complementation we may assume $y = z = 0$. Then the last two constraints rule out $(x_0, x_1, x_2) = (0, 0, 0)$ and $(1, 1, 1)$, so some cyclic pair $(x_i, x_{i+1})$ equals $(0, 1)$, violating the corresponding first constraint. Thus these five edges force $y \ne z$. Now take a second copy on a disjoint triple $x'_0, x'_1, x'_2$ sharing the same $y, z$, and flip the colour labels of $z$ in the second copy only; the second five edges force $y = z$. The resulting ten distinct $4$-edges on eight vertices admit no valid colouring, proving $\widetilde{m}_2(4) \le 10$ and hence $\widetilde{m}_2(4) = 10$. $\square$

*Remark on the $k = 4$ attribution.* All four arXiv versions of Bernshteyn and Kostochka [BK]—including equation (1.16) of the revised preprint `arXiv:1807.08178v4`—state only $9 \le \widetilde{m}_2(4) \le 10$ and explicitly note that *"the exact value of $\widetilde{m}_2(4)$ remains unknown."* The remark in Potapov [P] attributing tightness at $k = 4$ to Bernshteyn and Kostochka (*"proved that these bounds are tight for $k = 3, 4$"*) appears in both the arXiv v5 abstract (`arXiv:1905.04461v5`) and the published *Electronic Journal of Combinatorics* abstract (`29(3), #P3.37`, 2022), conflicting with [BK, (1.16)] and with Theorem 7 above. Potapov's odd-uniformity theorem ($\widetilde{m}_2(k) = 2^{k-1}$ for all odd $k \ge 3$) is completely separate and unaffected.

**Corollary 8.** *Let $\widetilde{m}_2'(k)$ be the minimum number of clauses in an unsatisfiable Boolean $k$-CNF ($k \ge 2$) in which each clause uses $k$ distinct variables and the variable sets of the clauses are pairwise distinct. Then for every $k \ge 2$,*
$$
  2^k + \max\big\{2,\, c k^{1/3}\big\} \ \le\ \widetilde{m}_2'(k) \ \le\ 2^k + 2^{\lceil k/2 \rceil},
$$
*where $c > 0$ is an absolute constant and the upper bound is [BK, Theorem 1.24]. In particular, at $k = 2$ the bounds coincide and yield the exact value*
$$
  \widetilde{m}_2'(2) = 6.
$$

*Proof.* In the formulation of Section 2, a single clause on a $k$-set $E$ forbids one word $u$ rather than an antipodal pair. Scaling $V(x) - 1$ by $2^k$ (instead of $2^{k-1}$) gives $g(x) = 2^k(V(x) - 1) \ge 0$ and $f = \widehat{g}$. Each clause now contributes $(-1)^{u \cdot y}$ to $f(y)$ for *every* subset $\operatorname{supp} y \subseteq E$, with no parity restriction. Thus $f$ is integer-valued, positive definite, supported on $B_k$, has $f(0) = s = m - 2^k \ge 0$ for $m$ clauses, and satisfies $|f(y)| = 1$ at all $m$ distinct clause supports of weight $k$. Positivity forces $s \ge 1$, and Theorem 2 applies at either parity to yield $k \le C s^3$.

If $s = 1$, then just as in the proof of Theorem 7, $\operatorname{supp} f = H \subseteq B_k$ is a linear subspace of dimension at most $k$ containing at least $2^k + 1$ vectors of weight $k$, which is impossible since $|H| \le 2^k$. Hence $\widetilde{m}_2'(k) \ge 2^k + 2$ for every $k \ge 2$, strengthening [BK, Theorem 1.23] ($\widetilde{m}_2'(k) \ge 2^k + 1$). Distinctness of clause supports remains essential.

At $k = 2$, the lower bound gives $\widetilde{m}_2'(2) \ge 6$, matching the upper bound $2^2 + 2^{\lceil 2/2 \rceil} = 6$ of [BK, Theorem 1.24]. Explicitly, on five variables $x_0, x_1, x_2, x_3, x_4$, the six clauses on pairwise distinct variable pairs
$$
  (\neg x_0 \lor x_1),\quad (\neg x_1 \lor x_2),\quad (\neg x_2 \lor \neg x_0),\quad
  (x_0 \lor x_3),\quad (\neg x_3 \lor x_4),\quad (\neg x_4 \lor x_0)
$$
(forbidding $(1,0)$ on $(x_0, x_1)$, $(1,0)$ on $(x_1, x_2)$, $(1,1)$ on $(x_2, x_0)$, $(0,0)$ on $(x_0, x_3)$, $(1,0)$ on $(x_3, x_4)$, and $(1,0)$ on $(x_4, x_0)$) are unsatisfiable: setting $x_0 = 1$ forces $x_1 = 1$ and $x_2 = 1$, falsifying $(\neg x_2 \lor \neg x_0)$, whereas setting $x_0 = 0$ forces $x_3 = 1$ and $x_4 = 1$, falsifying $(\neg x_4 \lor x_0)$. Thus $\widetilde{m}_2'(2) = 6$. $\square$

---

### Method credits

The small-doubling extraction in Section 3.2 is a self-contained form of the Balog–Szemerédi–Gowers theorem [BS, Go]. Section 3.3 adapts Sanders's quantitative continuity iteration [S2, Proposition 2.3] using the independent-character moment argument underlying Chang's spectral lemma [Ch], refining the accounting so that codimension is charged linearly to captured spectral mass and summed across the outer iteration. Section 7 combines the minimal-growth argument of Petridis [Pe] with the covering argument of Ruzsa [Ru]. We include these steps explicitly to make the exact role of [GGMT] transparent. For broader context on quantitative idempotent theorems and Boolean functions with small spectral norm, see Green and Sanders [GS, GS2], Sanders [S, S2], Beke, Goh, Hatami, Jaffe and Naylor [BGHJN], and Carenini [Ca]. Our application specifically requires the summed logarithmic cost across groups in (2); we make no claim of priority for individual harmonic-analysis tools.

A Lean 4 formalization released by Sinha [Si] on 27 December 2026 states that an integer-valued function of spectral norm at most $m$ on a finite abelian group is a signed sum of at most $2^{8192 m^3}$ coset indicators over at most $m$ subgroups. It uses no Freiman–Ruzsa hypothesis. We have not checked it independently. That statement bounds the total number of cosets. Read group by group, it gives a summed logarithmic cost of $O(m^4)$, whereas Proposition 3.1 gives $O(s^3)$ on the binary cube. Used in place of Proposition 3.1 in Sections 3.5–6, it would give $k \le C s^4$ without [GGMT]. This rate is weaker than Theorem 1 and stronger than Theorem 6.

---

## Formal verification

The accompanying repository contains a formalization in Lean 4.36.0 with Mathlib v4.36.0. It proves Theorems 1, 2, 6 and 7, the lower bound and the exact value in Corollary 8, Proposition 3.1 and Lemmas 3, 4 and 5. Each audited declaration depends only on propositional extensionality, classical choice and quotient soundness, and the proof libraries contain no `sorry`. The declaration `Headline.not_colourable_iff` shows that the antipodal pairs used in the proofs are equivalent to arbitrary matchings of forbidden words, so the formal minimum is the one defined in Section 1.

The first library has 25 audited declarations. Six of them take the polynomial Freiman–Ruzsa theorem in characteristic two as an explicit hypothesis. The second library proves that hypothesis from the theorem `PFR_conjecture` in the published formalization `teorth/pfr` (release v4.36.0) and restates the six bounds without it. Its audit lists seven declarations of ours together with `PFR_conjecture`, which is the work of the authors of that project. The cube-root bounds therefore hold in Lean with no unproved hypothesis. The other nineteen declarations, including the elementary divergence theorem and both exact values, do not involve the polynomial Freiman–Ruzsa theorem.

The formalization does not cover the upper bounds of [BK], the theorem of [P] for odd uniformities, the value $\widetilde{m}_2(2) = 3$ or explicit values of the constants. The earlier bound [BK, Theorem 1.18], excess at least one for even uniformities, was formalized independently in the public repository `lefttosolve2/open-math-agents` in November 2026. A separate comparison file states 32 of these declarations with intentional holes, so that the statements can be read and checked independently of the proofs.

| Declaration | Source | PFR |
|---|---|---|
| `Headline.mTilde2_divergence` | Theorem 6 | not used |
| `Headline.mTilde2_log_gap` | Theorem 6 | not used |
| `MainTheorems.theorem7_exact_k4` | Theorem 7 | not used |
| `MainTheorems.theorem7_dp_excess_ge_two` | Theorem 7 | not used |
| `MainTheorems.corollary8_exact_k2` | Corollary 8 | not used |
| `MainTheorems.corollary8_cnf_excess_ge_two` | Corollary 8 | not used |
| `Headline.not_colourable_iff` | Section 1 | not used |
| `Headline.mTilde2_eq` | Section 1 | not used |
| `Headline.mTilde2_mem` | Section 1 | not used |
| `Headline.mTilde2Prime_mem` | Section 1 | not used |
| `MainTheorems.theorem6_elementary_fourier_log_gap` | Theorem 6 | not used |
| `MainTheorems.theorem6_elementary_dp_divergence` | Theorem 6 | not used |
| `RigidityAndPositivity.lemma3_extraction` | Lemma 3 | not used |
| `PaperForms.lemma4` | Lemma 4 | not used |
| `PaperForms.lemma5` | Lemma 5 | not used |
| `SmallExact.bk10_canAntipodalCover` | Section 8 | not used |
| `SmallExact.three_by_three_impossibility` | Section 8 | not used |
| `SmallExact.even_k_ge_six_prod_lt` | Section 8 | not used |
| `SmallExact.cnf6_canUnaryCover` | Section 8 | not used |
| `Headline.mTilde2_cubic_gap` | Theorems 1 and 7 | hypothesis |
| `Headline.mTilde2Prime_cubic_gap` | Corollary 8 | hypothesis |
| `MainTheorems.theorem1_dp_cubic_gap` | Theorem 1 | hypothesis |
| `MainTheorems.theorem2_fourier_cubic_gap` | Theorem 2 | hypothesis |
| `MainTheorems.corollary8_cnf_cubic_gap` | Corollary 8 | hypothesis |
| `PaperForms.proposition_3_1` | Proposition 3.1 | hypothesis |
| `Unconditional.mTilde2_cubic_gap` | Theorems 1 and 7 | proved |
| `Unconditional.mTilde2Prime_cubic_gap` | Corollary 8 | proved |
| `Unconditional.theorem1_dp_cubic_gap` | Theorem 1 | proved |
| `Unconditional.theorem2_fourier_cubic_gap` | Theorem 2 | proved |
| `Unconditional.corollary8_cnf_cubic_gap` | Corollary 8 | proved |
| `Unconditional.proposition_3_1` | Proposition 3.1 | proved |
| `Unconditional.pfrChar2` | Section 3 | proved |
| `PFR_conjecture` | [GGMT] | upstream theorem |

## References

* **[BS]** A. Balog and E. Szemerédi, *A statistical theorem of set addition*, Combinatorica **14** (1994), no. 3, 263–268.
* **[BK]** A. Bernshteyn and A. Kostochka, *DP-colorings of hypergraphs*, European J. Combin. **78** (2019), 134–146; revised preprint `arXiv:1807.08178v4` (Theorems 1.17, 1.18, 1.23, 1.24, Problem 1.19, and equation (1.16) verified against `arXiv:1807.08178v4`). DOI: `10.1016/j.ejc.2019.01.011`.
* **[BGHJN]** C. Beke, M. K. Goh, H. Hatami, S. Jaffe, and D. Naylor, *A characterization of idempotent Schur multipliers*, `arXiv:2607.14316v3` (2026).
* **[Ca]** G. Carenini, *Blocky matrices and group idempotents*, `arXiv:2609.27951`, ECCC Report TR26-153 (2026).
* **[Ch]** M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. **113** (2002), no. 3, 399–419. DOI: `10.1215/S0012-7094-02-11331-3`.
* **[Go]** W. T. Gowers, *A new proof of Szemerédi's theorem for arithmetic progressions of length four*, Geom. Funct. Anal. **8** (1998), no. 3, 529–551.
* **[GGMT]** W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture of Marton*, Ann. of Math. (2) **201** (2025), no. 2, 515–549; `arXiv:2311.05762`.
* **[GS]** B. Green and T. Sanders, *Boolean functions with small spectral norm*, Geom. Funct. Anal. **18** (2008), no. 1, 144–162; `arXiv:math/0605524`.
* **[GS2]** B. Green and T. Sanders, *A quantitative version of the idempotent theorem in harmonic analysis*, Ann. of Math. (2) **168** (2008), no. 3, 1025–1054; `arXiv:math/0611286`.
* **[Pe]** G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*, Combinatorica **32** (2012), no. 6, 721–733; `arXiv:1101.3507`.
* **[P]** V. N. Potapov, *DP-colorings of uniform hypergraphs and splittings of Boolean hypercube into faces*, Electron. J. Combin. **29** (2022), no. 3, Paper No. 3.37; `arXiv:1905.04461v5`.
* **[Ru]** I. Z. Ruzsa, *An analog of Freiman's theorem in groups*, Astérisque **258** (1999), 323–326.
* **[S]** T. Sanders, *Bounds in Cohen's idempotent theorem*, J. Fourier Anal. Appl. **26** (2020), no. 2, Paper No. 25, 64 pp.; `arXiv:1610.07092`. DOI: `10.1007/s00041-020-09732-y`.
* **[S2]** T. Sanders, *Boolean functions with small spectral norm, revisited*, Math. Proc. Cambridge Philos. Soc. **167** (2019), no. 2, 335–344; `arXiv:1804.04050`. DOI: `10.1017/S030500411800035X`.
* **[Si]** A. Sinha, *A cubic bound in the finite abelian idempotent theorem (Lean 4 formalization)*, Zenodo, 27 December 2026 (unrefereed). DOI: `10.5281/zenodo.25698650`.
