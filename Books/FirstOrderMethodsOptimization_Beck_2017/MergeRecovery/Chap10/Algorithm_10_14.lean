import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_14
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_21
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_9
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → ℝ) (g : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

/- Algorithm 10.14 is `source-facing` in the chapter's fast proximal-gradient API.

Domain sampling:
- `T[...]` from Definition 10.9 is already the chapter owner for the constant-curvature
  prox-gradient step `x ↦ prox_(1 / L g) (x - (1 / L) ∇ f(x))`;
- `condition_number` from Definition 10.21 is already the chapter owner for `κ = L_f / σ`;
- `fista_constant_stepsize_x` / `fista_constant_stepsize_y` from Algorithm 10.13 set the local
  chapter style for accelerated-iterate owners, while Assumption 10.31 already exports the
  regularity instances needed to use such owners directly under `[hproblem]`;
- the genuinely new data in this item are the fixed condition number `κ = L_f / σ`, the resulting
  constant momentum coefficient, and the simultaneous recursions for `x^k` and `y^k`;
- as in Algorithm 10.13, the public owners should be the concrete recursive families `x^k` and
  `y^k` themselves, not an existential trajectory package or a public wrapper state.

Since the source names both `x^k` and `y^k`, the public API keeps those two sequences explicit.
The recursive pair used to implement the mutual update stays internal, and the theorem surface is
the atomic `zero`/`succ` API for `vfista_x` and `vfista_y`. -/

/- The fixed V-FISTA momentum coefficient
`(√κ - 1) / (√κ + 1)` determined by the chapter condition number
`κ(Lf.toNNReal, σ) = L_f / σ`. -/
private def source0_vfista_state
    (x0 : E) (Lf σ : PosReal) :
    ℕ → E × E
  | 0 => (x0, x0)
  | k + 1 =>
      let (xk, yk) := source0_vfista_state x0 Lf σ k
      let xNext := T[Lf; f, g] yk
      let β := vfista_momentum Lf σ
      (xNext, xNext + β • (xNext - xk))

/- Algorithm 10.14: the primal V-FISTA iterate family `x^k`, with `x^0 = y^0 = x0`,
`x^(k+1) = prox_(1 / L_f g) (y^k - (1 / L_f) ∇ f(y^k))`, and the companion extrapolated sequence
`y^k` defined by the fixed momentum coefficient `((√(L_f / σ) - 1) / (√(L_f / σ) + 1))`. -/
end
