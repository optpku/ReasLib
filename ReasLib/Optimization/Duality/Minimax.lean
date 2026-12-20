/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Operations
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Negation identities for minimax values

For the payoff `B(v)(w - v)` over a common feasible set, reversing the
difference negates the payoff and exchanges suprema with infima. Its
maximin is thus the negative of the reversed payoff's minimax, in both
the extended-real and real formulations. When the original extended-real
minimax and maximin agree, the same identity gives their common value.
-/

namespace ReasLib.Optimization.Duality

open Module
open scoped Pointwise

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


/-- The real maximin of `B v (w - v)` over `Q` is the negative of the real minimax of the
reversed payoff `B v (v - w)`. The identity holds for arbitrary feasible sets and payoff
images by the conventions for real conditional extrema. -/
public theorem real_maximin_eq_neg_reverse_minimax {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : Set E) (B : E → Dual ℝ E) :
    sSup ((fun v => sInf ((fun w => B v (w - v)) '' Q)) '' Q) =
      - sInf ((fun v => sSup ((fun w => B v (v - w)) '' Q)) '' Q) := by
  let F : E → ℝ := fun v => sInf ((fun w => B v (w - v)) '' Q)
  let G : E → ℝ := fun v => sSup ((fun w => B v (v - w)) '' Q)
  have hneg : ∀ v, G v = -F v := by
    intro v
    have hpayoff : (fun w => B v (v - w)) = fun w => -(B v (w - v)) := by
      funext w
      rw [← neg_sub w v, map_neg]
    dsimp only [F, G]
    rw [hpayoff, ← Set.image_image, Set.image_neg_eq_neg, Real.sSup_neg]
  have himage : G '' Q = (fun t : ℝ => -t) '' (F '' Q) := by
    rw [Set.image_image, show G = (fun v => -F v) from funext hneg]
  change sSup (F '' Q) = -sInf (G '' Q)
  rw [himage, Set.image_neg_eq_neg, Real.sInf_neg, neg_neg]

end ReasLib.Optimization.Duality
