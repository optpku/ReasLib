/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Infima of Lagrangian slices

The dual objective at a fixed multiplier is the infimum of the Lagrangian over
the primal variable, with values in `WithBot ℝ`. It lies below every primal
evaluation and equals the evaluation at any minimizer of the slice. If the
slice takes values below every real threshold, its infimum is bottom.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization

variable {X Λ : Type*}

/-- The dual objective of a real Lagrangian at a multiplier is the infimum of its
primal values, with bottom representing an unbounded-below slice. -/
def lagrangianInfimum (L : X → Λ → ℝ) (lam : Λ) : WithBot ℝ :=
  sInf (Set.range fun x => ((L x lam : ℝ) : WithBot ℝ))

/-- A primal evaluation bounds the dual objective from above. -/
theorem lagrangianInfimum_le (L : X → Λ → ℝ) (x : X) (lam : Λ) :
    lagrangianInfimum L lam ≤ ((L x lam : ℝ) : WithBot ℝ) :=
  csInf_le' ⟨x, rfl⟩

/-- At a minimizer of the Lagrangian slice the primal evaluation attains the dual value. -/
theorem lagrangianInfimum_eq_of_isMinOn (L : X → Λ → ℝ) {x : X} {lam : Λ}
    (h : IsMinOn (fun y => L y lam) Set.univ x) :
    lagrangianInfimum L lam = ((L x lam : ℝ) : WithBot ℝ) := by
  refine le_antisymm (lagrangianInfimum_le L x lam) ?_
  unfold lagrangianInfimum
  refine (le_csInf_iff' ?_).2 ?_
  · exact ⟨_, ⟨x, rfl⟩⟩
  rintro _ ⟨y, rfl⟩
  change ((L x lam : ℝ) : WithBot ℝ) ≤ ((L y lam : ℝ) : WithBot ℝ)
  exact WithBot.coe_le_coe.mpr ((isMinOn_iff.mp h) y (Set.mem_univ _))

/-- If the Lagrangian at a fixed multiplier takes a value below every real threshold,
its infimum over the primal space is bottom. -/
theorem lagrangianInfimum_eq_bot_of_unboundedBelow (L : X → Λ → ℝ) (lam : Λ)
    (h : ∀ a : ℝ, ∃ x : X, L x lam < a) :
    lagrangianInfimum L lam = ⊥ := by
  by_contra hbot
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hbot
  obtain ⟨x, hx⟩ := h b
  have hle := lagrangianInfimum_le L x lam
  rw [← hb] at hle
  exact (not_lt_of_ge (WithBot.coe_le_coe.mp hle)) hx

end ReasLib.Optimization
