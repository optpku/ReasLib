/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Normed.MultisetProducts
public import ReasLib.Algebra.BigOperators.MultisetProducts.Weighted
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-!
# Norm estimates for weighted multiset erasure products

For weights of norm at most one, the ordinary erasure sum of the factor norms
bounds the norm of the weighted sum.
-/

public section

namespace Multiset

/-- In a seminormed commutative ring with multiplicative norm and unit norm one, the
norm of a weighted erasure sum with unit-bounded weights is bounded by the
unweighted erasure sum of the factor norms. -/
theorem norm_sumEraseProdWeighted_le {α R : Type*}
    [SeminormedCommRing R] [NormOneClass R] [NormMulClass R]
    (g f : α → R) (s : Multiset α) (hg : ∀ v ∈ s, ‖g v‖ ≤ 1) :
    ‖sumEraseProdWeighted s g f‖ ≤ sumEraseProd (s.map (fun v => ‖f v‖)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v t ih =>
    have hv := hg v (mem_cons_self v t)
    have ht := ih (fun u hu => hg u (mem_cons_of_mem hu))
    rw [sumEraseProdWeighted_cons, map_cons, sumEraseProd_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Multiset.norm_prod_map]
    have hp : 0 ≤ (t.map (fun u => ‖f u‖)).prod :=
      Multiset.prod_nonneg (by
        intro r hr
        obtain ⟨u, _, rfl⟩ := mem_map.mp hr
        exact norm_nonneg _)
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hp)
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

end Multiset
