/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
noncomputable section
namespace OptlibRecovery.Quasiconvex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [hcomplete : CompleteSpace E]
variable {f : E → ℝ} {f' : E → (E →L[ℝ] ℝ)} {s : Set E} {x : E}
include hcomplete in
 theorem Quasiconvex_first_order_condition_right (h : HasFDerivAt f (f' x) x) (xs : x ∈ s)
    (hf : QuasiconvexOn ℝ s f) : ∀ y ∈ s, f y ≤ f x → f' x (y-x) ≤ 0 := by
  intro y hy hfy
  have hm : IsMaxOn f {z ∈ s | f z ≤ f x} x := fun z hz => hz.2
  exact hm.localize.hasFDerivWithinAt_nonpos h.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((hf (f x)).segment_subset ⟨xs, le_rfl⟩ ⟨hy, hfy⟩))
end OptlibRecovery.Quasiconvex
