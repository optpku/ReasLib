module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.CompleteLattice.Basic

namespace ReasLib.Optimization.Duality

open Module

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The payoff `⟨B(v), w - v⟩` is the negative of the reversed payoff `⟨B(v), v - w⟩` in
`EReal`. -/
public theorem dual_payoff_eq_neg_reverse
    (B : E → Dual ℝ E) (w v : E) :
    ((B v (w - v) : ℝ) : EReal) = -((B v (v - w) : ℝ) : EReal) := by
  have hreal : (B v) (w - v) = -((B v) (v - w)) := by
    rw [← neg_sub v w, map_neg]
  rw [hreal, EReal.coe_neg]

/-- The maximin value of `⟨B(v), w - v⟩` equals the negative of the reversed minimax value of
`⟨B(v), v - w⟩` over the same feasible set `Q` in `EReal`. -/
public theorem dual_maximin_eq_neg_reverse_minimax
    (Q : Set E) (B : E → Dual ℝ E) :
    (⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal)) =
      -⨅ v : Q, ⨆ w : Q, ((B v (v - w) : ℝ) : EReal) := by
  -- Push negation through the outer `⨆` and the inner `⨅`, then rewrite the slice payoff.
  have hneg :
      -(⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal)) =
        ⨅ v : Q, ⨆ w : Q, ((B v (v - w) : ℝ) : EReal) := by
    calc
      -(⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal))
          = ⨅ v : Q, -(⨅ w : Q, ((B v (w - v) : ℝ) : EReal)) := by
              exact
                (EReal.negOrderIso.map_iSup
                  (fun v : Q => ⨅ w : Q, ((B v (w - v) : ℝ) : EReal)))
      _ = ⨅ v : Q, ⨆ w : Q, ((B v (v - w) : ℝ) : EReal) := by
            refine iInf_congr fun v => ?_
            -- For each fixed `v`, negation turns the inner infimum into a supremum.
            calc
              -(⨅ w : Q, ((B v (w - v) : ℝ) : EReal))
                  = ⨆ w : Q, -((B v (w - v) : ℝ) : EReal) := by
                      exact
                        (EReal.negOrderIso.map_iInf
                          (fun w : Q => ((B v (w - v) : ℝ) : EReal)))
              _ = ⨆ w : Q, ((B v (v - w) : ℝ) : EReal) := by
                    refine iSup_congr fun w => ?_
                    simp only [dual_payoff_eq_neg_reverse B (w : E) (v : E), neg_neg]
  -- Rewrite the target from the negated identity by cancelling the outer double negation.
  calc
    (⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal))
        = -(-(⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal))) := by
            simp
    _ = -⨅ v : Q, ⨆ w : Q, ((B v (v - w) : ℝ) : EReal) := by
          rw [hneg]

/-- If the extended-real minimax and maximin values of
`(w, v) ↦ ⟨B(v), w - v⟩` coincide, then that common value is also the negative of
the infimum over `v ∈ Q` of the supremum over `w ∈ Q` of `⟨B(v), v - w⟩`. -/
public theorem dual_minimax_eq_neg_reverse_minimax
    (Q : Set E) (B : E → Dual ℝ E)
    (hminimax :
      (⨅ w : Q, ⨆ v : Q, ((B v (w - v) : ℝ) : EReal)) =
        (⨆ v : Q, ⨅ w : Q, ((B v (w - v) : ℝ) : EReal))) :
    (⨅ w : Q, ⨆ v : Q, ((B v (w - v) : ℝ) : EReal)) =
      -⨅ v : Q, ⨆ w : Q, ((B v (v - w) : ℝ) : EReal) := by
  exact hminimax.trans (dual_maximin_eq_neg_reverse_minimax Q B)

end ReasLib.Optimization.Duality
