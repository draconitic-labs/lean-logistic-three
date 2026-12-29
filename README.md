# Two exact formulas for the logistic map at three

For $f(x)=3x(1-x)$ and any real starting point, the [four-page note](Note.pdf) gives an analytic formula and a finite path sum for $f^{\circ n}(x)$. Both answer the [MathPuzzle question](https://www.mathpuzzle.com/prizes.html). The proofs are checked in Lean 4.36.0 with Mathlib.

## The answers

Set $b_0=1$ and define

$$
b_j = \frac{\sum_{i=0}^{j-1}b_i b_{j-1-i}}{3^j-1},\qquad
F(t) = t\sum_{j=0}^\infty b_j(-t)^j.
$$

The series converges everywhere on the real line and satisfies $F(3t)=f(F(t))$. Its restriction to $t\le 1$ is strictly increasing and covers every $u\le 1/2$. Write $H$ for the inverse on that branch. For every $n\ge 1$,

$$
f^{\circ n}(x) = F\left(3^n H(\min(x,1-x))\right).
$$

The fold uses the symmetry of the first step. At time zero return $x$ itself. The note gives $H$ by a sublevel set length or by a convergent limit of nested square roots. For inputs in $[0,1]$, $n+m$ roots and $2^{n+2}+m$ series terms give absolute error at most $2/3^m$ in exact arithmetic.

For a **finite arithmetic expression**, sum over all paths $D=(1=d_0<\cdots< d_r)$ of length $0\le r\le n$ with $d_{i+1}\le 2d_i$. Write $e_i=d_{i+1}-d_i$. Then

$$
f^{\circ n}(x) =
\sum_D x^{d_r}
\left(\prod_{i=0}^{r-1} 3^{d_i}(-1)^{e_i}\binom{d_i}{e_i}\right)
\left(\sum_{j\in D}\frac{3^{jn}}{\prod_{k\in D\setminus\{j\}}(3^j-3^k)}\right).
$$

At time two, the four paths give $9x-36x^2+54x^3-27x^4$. The finite sum also works over a field when the multiplier has distinct nonnegative powers. In particular, the $3$ in the expression can be replaced throughout by any real $a>1$, using the map $x\mapsto ax(1-x)$.

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints axiom dependencies. Only the standard `propext`, `Classical.choice` and `Quot.sound` are needed. All declarations below are in the `Logistic` namespace.

| Result | Declaration |
|---|---|
| Coefficient recurrence and global convergence | [coeff_succ and summable](Iterates/Series.lean) |
| Scaling and strict monotonicity | [triple and strict](Iterates/Branch.lean) |
| Inverse branch and radical error | [inverse and inverse_error](Iterates/Inverse.lean) |
| Formula for all real inputs | [formula](Iterates/Main.lean) |
| Equivalent length expression | [formula_length](Iterates/Length.lean) |
| Stability on the nonnegative axis | [nonexpanding](Iterates/Stability.lean) |
| Finite precision guarantee | [approx_error and precision](Iterates/Truncation.lean) |
| Divided differences and strict paths | [dd_zero](Iterates/Differences.lean) and [expansion_next](Iterates/Paths.lean) |
| Finite formula and generalization | [finite_formula and expansion_eq](Iterates/Finite.lean) |

## Try the example

[The evaluator](evaluate.py) uses rational arithmetic for the finite sum. Use Python 3.11 or later. Path counts grow quickly, so keep $n$ small.

```sh
python evaluate.py 1/7 4 --exact
# 23152490022474/33232930569601
```

For the analytic formula, install [python-flint](https://python-flint.readthedocs.io/) in a virtual environment. Arb accounts for rounding. The script widens its result by the analytic error bound. The Python implementation is tested separately from the Lean theorems.

```sh
python -m pip install python-flint==0.9.0
python evaluate.py 1/7 4 --m 48
# [0.6966731379282020563025 +/- 5.94e-23]
python evaluate.py --check
# 126 exact evaluations and 91 interval checks passed.
```

The aim is an exact expression. Direct iteration is usually much faster. The note links related work on [transfer matrices](https://doi.org/10.1016/0378-4371(95)00163-2), [Carleman linearization](https://arxiv.org/abs/math-ph/0002044) and [Schröder’s functional equation](https://arxiv.org/abs/1005.5030). No priority or elementary closed form is claimed.

[Source for the note](Note.tex) · [Apache 2.0 license](LICENSE)
