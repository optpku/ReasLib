/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InequalityAlternative
import ReasLib.Analysis.Convex.Polyhedral.CoordinateOperations
import ReasLib.Analysis.Convex.Polyhedral.Separation
import ReasLib.Analysis.Convex.Orthant
import ReasLib.Analysis.Convex.AffineFunction
import ReasLib.Analysis.Convex.Affine
import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Data.EReal.FiniteSum
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Alternative for strict convex and weak affine inequalities

Consider strict proper convex inequalities and weak affine inequalities on
a convex set in finite real coordinates. Assume the convex functions are
finite on the relative interior and the affine inequalities are feasible
there. Exactly one of simultaneous feasibility and a multiplier certificate
holds. The certificate is a weighted sum that is nonnegative on the whole
set, with nonnegative weights and a positive weight on a strict constraint.

The module also proves convexity of the image that records strict upper
bounds for the convex constraints and exact values for the affine constraints.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 21.
-/

public section

open scoped BigOperators Matrix Pointwise Topology

namespace ConvexInequality

set_option linter.unnecessarySimpa false

/-- An affine function nonnegative on a set and zero at a relative interior point vanishes throughout
the set. -/
private theorem affine_eq_zero_on_of_ri
    {n : ℕ}
    (C : Set (Fin n → ℝ))
    (x0 : Fin n → ℝ)
    (hx0ri : x0 ∈ euclideanRelativeInterior_fin n C)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hg_nonneg : ∀ x : Fin n → ℝ, x ∈ C → 0 ≤ g x)
    (hg_x0 : g x0 = 0) :
    ∀ x : Fin n → ℝ, x ∈ C → g x = 0 := by
  intro x hxC
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hx0C : x0 ∈ C :=
    intrinsicInterior_subset (by simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior] using hx0ri)
  have hx0riE :
      e.symm x0 ∈ euclideanRelativeInterior n (e.symm '' C) :=
    (mem_euclideanRelativeInterior_fin_iff (n := n) (C := C) (x := x0)).1 hx0ri
  have hx0A : e.symm x0 ∈ affineSpan ℝ (e.symm '' C) := by
    exact (subset_affineSpan ℝ (s := (e.symm '' C))) (by exact ⟨x0, hx0C, rfl⟩)
  have hxA : e.symm x ∈ affineSpan ℝ (e.symm '' C) := by
    exact (subset_affineSpan ℝ (s := (e.symm '' C))) (by exact ⟨x, hxC, rfl⟩)
  have hvDir : e.symm x - e.symm x0 ∈ (affineSpan ℝ (e.symm '' C)).direction := by
    exact (affineSpan ℝ (e.symm '' C)).vsub_mem_direction hxA hx0A
  rcases
      exists_add_sub_mem_of_mem_ri_of_mem_direction
        (n := n) (C := (e.symm '' C)) (x := e.symm x0) (v := e.symm x - e.symm x0)
        hx0riE hvDir with
    ⟨ε, hεpos, _hplusC, hminusC⟩
  have hminusC_fin : x0 - ε • (x - x0) ∈ C := by
    have hminusImage :
        e.symm (x0 - ε • (x - x0)) ∈ e.symm '' C := by
      simpa [e, map_sub, map_smul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
        smul_sub] using hminusC
    rcases hminusImage with ⟨y, hyC, hyEq⟩
    have hyx : y = x0 - ε • (x - x0) := e.symm.injective hyEq
    simpa [hyx] using hyC
  have hg_minus_nonneg : 0 ≤ g (x0 - ε • (x - x0)) :=
    hg_nonneg (x0 - ε • (x - x0)) hminusC_fin
  have hdecomp := AffineMap.decomp g
  have hg_formula :
      g (x0 - ε • (x - x0)) = g x0 - ε * (g x - g x0) := by
    have hgx0 : g x0 = g.linear x0 + g 0 := by
      simpa [Pi.add_apply] using congrArg (fun h => h x0) hdecomp
    have hgx : g x = g.linear x + g 0 := by
      simpa [Pi.add_apply] using congrArg (fun h => h x) hdecomp
    have hgminus : g (x0 - ε • (x - x0)) = g.linear (x0 - ε • (x - x0)) + g 0 := by
      simpa [Pi.add_apply] using congrArg (fun h => h (x0 - ε • (x - x0))) hdecomp
    calc
      g (x0 - ε • (x - x0)) = g.linear (x0 - ε • (x - x0)) + g 0 := hgminus
      _ = (g.linear x0 + g 0) - ε * ((g.linear x + g 0) - (g.linear x0 + g 0)) := by
            simp [g.linear.map_sub, g.linear.map_smul]
            ring
      _ = g x0 - ε * (g x - g x0) := by rw [hgx0, hgx]
  have hcalc : 0 ≤ -ε * g x := by
    have : 0 ≤ g x0 - ε * (g x - g x0) := by
      simpa [hg_formula] using hg_minus_nonneg
    simpa [hg_x0] using this
  have hgx_le : g x ≤ 0 := by
    nlinarith [hcalc, hεpos]
  exact le_antisymm hgx_le (hg_nonneg x hxC)

/-- A nonnegative affine weight vector whose weighted sum vanishes on the base set is nonnegative on
the strict upper image. -/
private theorem upper_support_nonneg_of_vanishes
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (lamAffineSupport : Fin l → ℝ)
    (hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (hAffineSupport_zero_on_C :
      ∀ x : Fin n → ℝ, x ∈ C → (∑ j : Fin l, lamAffineSupport j * fAffine j x) = 0) :
    ∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j := by
  intro u hu
  rcases (show u ∈ {u : Fin l → ℝ |
      ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)} from by
      simpa [hU_def] using hu) with ⟨x, hxC, _hxStrict, hxLeU⟩
  have hLower :
      (∑ j : Fin l, lamAffineSupport j * fAffine j x) ≤
        ∑ j : Fin l, lamAffineSupport j * u j := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact mul_le_mul_of_nonneg_left (hxLeU j) (hlamAffineSupport_nonneg j)
  have hZero : (∑ j : Fin l, lamAffineSupport j * fAffine j x) = 0 :=
    hAffineSupport_zero_on_C x hxC
  calc
    0 = ∑ j : Fin l, lamAffineSupport j * fAffine j x := hZero.symm
    _ ≤ ∑ j : Fin l, lamAffineSupport j * u j := hLower

/-- If the weighted affine sum vanishes on the base set, a negative-support witness whenever zero is
absent forces zero to belong to the upper image. -/
private theorem zero_mem_of_vanishing_and_negative_witness
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (lamAffineSupport : Fin l → ℝ)
    (hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (hzeroNotMemU_to_existsNegativeSupportWitness :
      ((fun _ : Fin l => (0 : ℝ)) ∉ U) →
        ∃ u : Fin l → ℝ, u ∈ U ∧ (∑ j : Fin l, lamAffineSupport j * u j) < 0)
    (hAffineSupport_zero_on_C :
      ∀ x : Fin n → ℝ, x ∈ C → (∑ j : Fin l, lamAffineSupport j * fAffine j x) = 0) :
    (fun _ : Fin l => (0 : ℝ)) ∈ U := by
  have hSupport_nonneg_on_U :
      ∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j := by
    exact
      upper_support_nonneg_of_vanishes
        C fStrict fAffine U hU_def lamAffineSupport hlamAffineSupport_nonneg
        hAffineSupport_zero_on_C
  by_contra hzero
  obtain ⟨u, hu, hneg⟩ := hzeroNotMemU_to_existsNegativeSupportWitness hzero
  exact (not_lt_of_ge (hSupport_nonneg_on_U u hu)) hneg

/-- The image of feasible points under strict upper bounds in the convex block and exact values in the
affine block. -/
@[expose] def mixedStrictEqualityImage
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ) : Set (Fin (k + l) → ℝ) :=
  {z : Fin (k + l) → ℝ |
    ∃ x, x ∈ C ∧
      (∀ i : Fin k, fStrict i x < (z (Fin.castAdd l i) : EReal)) ∧
      (∀ j : Fin l, fAffine j x = z (Fin.natAdd k j))}

/-- Membership gives a point in the base set with strict bounds and exact affine coordinates. -/
theorem mem_mixedStrictEqualityImage_iff {n k l : ℕ} {C : Set (Fin n → ℝ)}
    {fStrict : Fin k → (Fin n → ℝ) → EReal} {fAffine : Fin l → (Fin n → ℝ) → ℝ}
    {z : Fin (k + l) → ℝ} :
    z ∈ mixedStrictEqualityImage C fStrict fAffine ↔
      ∃ x ∈ C, (∀ i : Fin k, fStrict i x < (z (Fin.castAdd l i) : EReal)) ∧
        (∀ j : Fin l, fAffine j x = z (Fin.natAdd k j)) :=
  Iff.rfl

/-- The strict-bound and exact-affine image is convex when the base set is convex, the strict
constraints are proper convex, and the equality coordinates are affine. -/
theorem convex_mixedStrictEqualityImage
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (hfStrict : ∀ i : Fin k,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hAffine : ∀ j : Fin l, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g) :
    Convex ℝ (mixedStrictEqualityImage C fStrict fAffine) := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨x, hxC, hxStrict, hxAffineEq⟩
  rcases hv with ⟨y, hyC, hyStrict, hyAffineEq⟩
  refine ⟨a • x + b • y, hC hxC hyC ha hb hab, ?_, ?_⟩
  · intro i
    have hconvToReal :
        ConvexOn ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i))
          (fun x => (fStrict i x).toReal) :=
      convexOn_toReal_effectiveDomain (hfStrict i)
    have hxLtTop : fStrict i x < (⊤ : EReal) := lt_of_lt_of_le (hxStrict i) (by simp)
    have hyLtTop : fStrict i y < (⊤ : EReal) := lt_of_lt_of_le (hyStrict i) (by simp)
    have hxDom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i) := by
      simpa [effectiveDomain_eq] using hxLtTop
    have hyDom : y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i) := by
      simpa [effectiveDomain_eq] using hyLtTop
    have hzDom :
        a • x + b • y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i) :=
      hconvToReal.1 hxDom hyDom ha hb hab
    have hzToRealLe :
        (fStrict i (a • x + b • y)).toReal ≤
          a * (fStrict i x).toReal + b * (fStrict i y).toReal :=
      hconvToReal.2 hxDom hyDom ha hb hab
    have hproperFinite :
        ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i) ∧
          Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i)) ∧
            ∀ x' ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i),
              fStrict i x' ≠ ⊥ ∧ fStrict i x' ≠ ⊤ :=
      (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
        (Set.univ : Set (Fin n → ℝ)) (fStrict i)).1 (hfStrict i)
    have hxNeTop : fStrict i x ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top hxDom
    have hyNeTop : fStrict i y ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top hyDom
    have hzNeTop : fStrict i (a • x + b • y) ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top hzDom
    have hxNeBot : fStrict i x ≠ (⊥ : EReal) := (hproperFinite.2.2 x hxDom).1
    have hyNeBot : fStrict i y ≠ (⊥ : EReal) := (hproperFinite.2.2 y hyDom).1
    have hzNeBot : fStrict i (a • x + b • y) ≠ (⊥ : EReal) :=
      (hproperFinite.2.2 (a • x + b • y) hzDom).1
    have hxRealLt : (fStrict i x).toReal < u (Fin.castAdd l i) := by
      have hxStrictE :
          (((fStrict i x).toReal : ℝ) : EReal) < (u (Fin.castAdd l i) : EReal) := by
        simpa [EReal.coe_toReal hxNeTop hxNeBot] using hxStrict i
      exact (EReal.coe_lt_coe_iff).1 hxStrictE
    have hyRealLt : (fStrict i y).toReal < v (Fin.castAdd l i) := by
      have hyStrictE :
          (((fStrict i y).toReal : ℝ) : EReal) < (v (Fin.castAdd l i) : EReal) := by
        simpa [EReal.coe_toReal hyNeTop hyNeBot] using hyStrict i
      exact (EReal.coe_lt_coe_iff).1 hyStrictE
    have hrightLt :
        a * (fStrict i x).toReal + b * (fStrict i y).toReal <
          a * u (Fin.castAdd l i) + b * v (Fin.castAdd l i) := by
      have hax_le :
          a * (fStrict i x).toReal ≤ a * u (Fin.castAdd l i) :=
        (mul_le_mul_of_nonneg_left hxRealLt.le ha)
      have hby_le :
          b * (fStrict i y).toReal ≤ b * v (Fin.castAdd l i) :=
        (mul_le_mul_of_nonneg_left hyRealLt.le hb)
      have hab_pos : 0 < a ∨ 0 < b := by
        by_cases ha0 : a = 0
        · right
          have : b = 1 := by linarith
          linarith
        · left
          exact lt_of_le_of_ne ha (Ne.symm ha0)
      rcases hab_pos with ha_pos | hb_pos
      · have hax_lt :
            a * (fStrict i x).toReal < a * u (Fin.castAdd l i) :=
          mul_lt_mul_of_pos_left hxRealLt ha_pos
        exact add_lt_add_of_lt_of_le hax_lt hby_le
      · have hby_lt :
            b * (fStrict i y).toReal < b * v (Fin.castAdd l i) :=
          mul_lt_mul_of_pos_left hyRealLt hb_pos
        exact add_lt_add_of_le_of_lt hax_le hby_lt
    have hzRealLt :
        (fStrict i (a • x + b • y)).toReal <
          a * u (Fin.castAdd l i) + b * v (Fin.castAdd l i) :=
      lt_of_le_of_lt hzToRealLe hrightLt
    have hzRealLtE :
        (((fStrict i (a • x + b • y)).toReal : ℝ) : EReal) <
          ((a * u (Fin.castAdd l i) + b * v (Fin.castAdd l i) : ℝ) : EReal) := by
      exact_mod_cast hzRealLt
    have hzCoe :
        (((fStrict i (a • x + b • y)).toReal : ℝ) : EReal) =
          fStrict i (a • x + b • y) :=
      EReal.coe_toReal hzNeTop hzNeBot
    simpa [hzCoe, Pi.add_apply, smul_eq_mul] using hzRealLtE
  · intro j
    rcases hAffine j with ⟨g, hg⟩
    have hzEq : fAffine j (a • x + b • y) = a * fAffine j x + b * fAffine j y := by
      have hdecomp := AffineMap.decomp g
      have hgx : g x = g.linear x + g 0 := by
        simpa [Pi.add_apply] using congrArg (fun h => h x) hdecomp
      have hgy : g y = g.linear y + g 0 := by
        simpa [Pi.add_apply] using congrArg (fun h => h y) hdecomp
      have hgxy : g (a • x + b • y) = g.linear (a • x + b • y) + g 0 := by
        simpa [Pi.add_apply] using congrArg (fun h => h (a • x + b • y)) hdecomp
      calc
        fAffine j (a • x + b • y) = g (a • x + b • y) := by simp [hg]
        _ = a * g x + b * g y := by
              rw [hgxy, g.linear.map_add, g.linear.map_smul, g.linear.map_smul, hgx, hgy]
              have hab' : b = 1 - a := by linarith
              rw [hab']
              simp [smul_eq_mul]
              ring_nf
        _ = a * fAffine j x + b * fAffine j y := by simp [hg]
    calc
      fAffine j (a • x + b • y) = a * fAffine j x + b * fAffine j y := hzEq
      _ = a * u (Fin.natAdd k j) + b * v (Fin.natAdd k j) := by
            rw [hxAffineEq j, hyAffineEq j]
      _ = (a • u + b • v) (Fin.natAdd k j) := by
            simp [Pi.add_apply, smul_eq_mul]

/-- Every positive shifted strict-feasible point yields a point in the
mixed strict/equality image. -/
private theorem mixedImage_nonempty_of_all_shifts
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x < ε)) :
    (mixedStrictEqualityImage C fStrict fAffine).Nonempty := by
  rcases hAllShiftedPrimal 1 (by norm_num) with ⟨x, hxC, hxStrict, _hxAffineLt⟩
  let z : Fin (k + l) → ℝ := Fin.append (fun _ : Fin k => (0 : ℝ)) (fun j : Fin l => fAffine j x)
  refine ⟨z, x, hxC, ?_, ?_⟩
  · intro i
    simpa [z, Fin.append] using hxStrict i
  · intro j
    simp [z, Fin.append]

/-- The mixed strict/equality image is disjoint from the nonpositive
orthant exactly when the target primal system is infeasible. -/
private theorem mixedImage_disjoint_nonpositive_of_infeasible
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hNotPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0))) :
    Disjoint (mixedStrictEqualityImage C fStrict fAffine)
      {z : Fin (k + l) → ℝ | ∀ q : Fin (k + l), z q ≤ 0} := by
  refine Set.disjoint_left.2 ?_
  intro z hzImage hzOrthant
  rcases hzImage with ⟨x, hxC, hxStrict, hxAffineEq⟩
  have hxStrictNeg : ∀ i : Fin k, fStrict i x < (0 : EReal) := by
    intro i
    have hzNonpos : z (Fin.castAdd l i) ≤ 0 := hzOrthant (Fin.castAdd l i)
    have hzNonposE : (z (Fin.castAdd l i) : EReal) ≤ (0 : EReal) := by
      exact_mod_cast hzNonpos
    exact lt_of_lt_of_le (hxStrict i) hzNonposE
  have hxAffineLe : ∀ j : Fin l, fAffine j x ≤ 0 := by
    intro j
    have hzNonpos : z (Fin.natAdd k j) ≤ 0 := hzOrthant (Fin.natAdd k j)
    simpa [hxAffineEq j] using hzNonpos
  exact hNotPrimal ⟨x, hxC, hxStrictNeg, hxAffineLe⟩

/-- If all positive shifts of the weak block are feasible while the original mixed system is
infeasible, proper separation yields a certificate with a nonzero strict multiplier. -/
private theorem exists_mixedCertificate_of_all_shifts
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (hfStrict : ∀ i : Fin k,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (hdomStrict :
      ∀ i : Fin k,
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hAffine : ∀ j : Fin l, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g)
    (hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ j : Fin l, fAffine j x ≤ 0)
    (hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x < ε))
    (hNotPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0))) :
    ∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
      (∀ i : Fin k, 0 ≤ lamStrict i) ∧
        (∀ j : Fin l, 0 ≤ lamAffine j) ∧
          (∃ i : Fin k, lamStrict i ≠ 0) ∧
            (∀ x, x ∈ C →
              (0 : EReal) ≤
                (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                  ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
  let C₁ : Set (Fin (k + l) → ℝ) := mixedStrictEqualityImage C fStrict fAffine
  let C₂ : Set (Fin (k + l) → ℝ) := {z : Fin (k + l) → ℝ | ∀ q : Fin (k + l), z q ≤ 0}
  have hC₁ne : C₁.Nonempty := by
    simpa [C₁] using
      mixedImage_nonempty_of_all_shifts
        C fStrict fAffine hAllShiftedPrimal
  have hC₁conv : Convex ℝ C₁ := by
    simpa [C₁] using
      convex_mixedStrictEqualityImage
        C hC fStrict hfStrict fAffine hAffine
  have hC₂data : C₂.Nonempty ∧ Convex ℝ C₂ := by
    simpa [C₂] using nonempty_convex_nonpositiveOrthant (k + l)
  have hC₂poly : IsPolyhedralConvexSet (k + l) C₂ := by
    simpa [C₂] using isPolyhedralConvexSet_nonpositiveOrthant (k + l)
  have hC₁C₂_disjoint : Disjoint C₁ C₂ := by
    simpa [C₁, C₂] using
      mixedImage_disjoint_nonpositive_of_infeasible
        C fStrict fAffine hNotPrimal
  have hC₂riC₁_disjoint : Disjoint C₂ (intrinsicInterior ℝ C₁) := by
    refine Set.disjoint_left.2 ?_
    intro z hzC₂ hzri
    exact hC₁C₂_disjoint.le_bot ⟨intrinsicInterior_subset hzri, hzC₂⟩
  have hleftRiEmpty :
      C₂ ∩ intrinsicInterior ℝ C₁ = (∅ : Set (Fin (k + l) → ℝ)) := by
    simpa [Set.disjoint_iff_inter_eq_empty] using hC₂riC₁_disjoint
  rcases
      (exists_properSeparation_not_subset_right_iff
        (n := k + l) C₂ C₁ hC₂data.1 hC₁ne hC₁conv hC₂poly).2 hleftRiEmpty with
    ⟨H, hHproper21, hC₁_not_subsetH⟩
  have hHproper12 : HyperplaneSeparatesProperly (k + l) H C₁ C₂ :=
    hHproper21.symm
  rcases hyperplaneSeparatesProperly_oriented (k + l) H C₁ C₂ hHproper12 with
    ⟨b, α, hb_ne_zero, hHdef, hC₁_lower, hC₂_upper, _hNotBoth⟩
  let O : Set (Fin (k + l) → ℝ) := {o : Fin (k + l) → ℝ | ∀ q : Fin (k + l), o q < 0}
  have hO_upper : ∀ o ∈ O, o ⬝ᵥ b ≤ α := by
    intro o ho
    exact hC₂_upper o (by
      intro q
      exact (ho q).le)
  have hb_nonneg : ∀ q : Fin (k + l), 0 ≤ b q :=
    nonneg_coefficients_of_le_on_openNegativeOrthant b α hO_upper
  have hα_nonneg : 0 ≤ α :=
    nonneg_bound_of_le_on_openNegativeOrthant b α hO_upper hb_ne_zero
      hb_nonneg
  let lamStrict : Fin k → ℝ := fun i => b (Fin.castAdd l i)
  let lamAffine : Fin l → ℝ := fun j => b (Fin.natAdd k j)
  classical
  choose gAffine hgAffine using hAffine
  let gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ := ∑ j : Fin l, lamAffine j • gAffine j
  have hgSupport (x : Fin n → ℝ) : gSupport x = ∑ j : Fin l, lamAffine j * fAffine j x := by
    dsimp only [gSupport]
    rw [AffineMap.sum_smul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun f : (Fin n → ℝ) → ℝ =>
      lamAffine j * f x) (hgAffine j).symm
  have hproperSupport := gSupport.properConvexFunctionOn_coe
  have hdomSupport : euclideanRelativeInterior_fin n C ⊆
      effectiveDomain Set.univ (fun x => (gSupport x : EReal)) := by
    rw [effectiveDomain_univ_coe_real]
    exact Set.subset_univ _
  let fAug : Fin (k + 1) → (Fin n → ℝ) → EReal :=
    Fin.append fStrict (fun _ x => ((gSupport x : ℝ) : EReal))
  let lAug : Fin (k + 1) → ℝ := Fin.append lamStrict (fun _ : Fin 1 => (1 : ℝ))
  have hlStrict_nonneg : ∀ i : Fin k, 0 ≤ lamStrict i := by
    intro i
    exact hb_nonneg (Fin.castAdd l i)
  have hlAffine_nonneg : ∀ j : Fin l, 0 ≤ lamAffine j := by
    intro j
    exact hb_nonneg (Fin.natAdd k j)
  have hfAug :
      ∀ q : Fin (k + 1),
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fAug q) := by
    intro q
    refine Fin.addCases ?_ ?_ q
    · intro i
      simpa [fAug] using hfStrict i
    · intro j
      have hj0 : j = (0 : Fin 1) := Subsingleton.elim j 0
      subst hj0
      simpa [fAug] using hproperSupport
  have hdomAug :
      ∀ q : Fin (k + 1),
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fAug q) := by
    intro q
    refine Fin.addCases ?_ ?_ q
    · intro i
      simpa [fAug] using hdomStrict i
    · intro j
      have hj0 : j = (0 : Fin 1) := Subsingleton.elim j 0
      subst hj0
      simpa [fAug] using hdomSupport
  have hriRealAug :
      ∀ x ∈ euclideanRelativeInterior_fin n C,
        0 ≤ ∑ q : Fin (k + 1), lAug q * (fAug q x).toReal := by
    intro x hxri
    have hxC : x ∈ C := intrinsicInterior_subset (by simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior] using hxri)
    have hxDom : ∀ i : Fin k, x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i) := by
      intro i
      exact hdomStrict i hxri
    let S : ℝ := ∑ i : Fin k, lamStrict i
    let F : ℝ := ∑ i : Fin k, lamStrict i * (fStrict i x).toReal + gSupport x
    have hF_nonneg :
        0 ≤ F := by
      by_contra hFneg
      have hFltα : F < α := lt_of_not_ge (by linarith [hα_nonneg])
      let ε : ℝ := (α - F) / (S + 1)
      have hS_nonneg : 0 ≤ S := by
        dsimp [S]
        exact Finset.sum_nonneg (by
          intro i hi
          exact hlStrict_nonneg i)
      have hS1_pos : 0 < S + 1 := by
        linarith
      have hε_pos : 0 < ε := by
        dsimp [ε]
        exact div_pos (by linarith) hS1_pos
      let z : Fin (k + l) → ℝ :=
        Fin.append (fun i : Fin k => (fStrict i x).toReal + ε) (fun j : Fin l => fAffine j x)
      have hz_mem : z ∈ C₁ := by
        refine ⟨x, hxC, ?_, ?_⟩
        · intro i
          have hneTop : fStrict i x ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top (hxDom i)
          have hfinite_i :
              ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i) ∧
                Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i)) ∧
                  ∀ x' ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i),
                    fStrict i x' ≠ ⊥ ∧ fStrict i x' ≠ ⊤ :=
            (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
              (Set.univ : Set (Fin n → ℝ)) (fStrict i)).1 (hfStrict i)
          have hneBot : fStrict i x ≠ (⊥ : EReal) := (hfinite_i.2.2 x (hxDom i)).1
          have hreal :
              (fStrict i x).toReal < (fStrict i x).toReal + ε := by
            linarith
          have hrealE :
              (((fStrict i x).toReal : ℝ) : EReal) <
                (((fStrict i x).toReal + ε : ℝ) : EReal) := by
            exact_mod_cast hreal
          simpa [z, Fin.append, EReal.coe_toReal hneTop hneBot] using hrealE
        · intro j
          simp [z, Fin.append]
      have hsep_z : α ≤ z ⬝ᵥ b := hC₁_lower z hz_mem
      have hz_dot :
          z ⬝ᵥ b =
            ∑ i : Fin k, ((fStrict i x).toReal + ε) * lamStrict i + gSupport x := by
        rw [dotProduct, Fin.sum_univ_add]
        simp [z, lamStrict, lamAffine, hgSupport x, mul_comm, mul_left_comm, mul_assoc]
      have hε_mul : ε * (S + 1) = α - F := by
        have hS1_ne : S + 1 ≠ 0 := by linarith
        dsimp [ε]
        field_simp [hS1_ne]
      have hF_eps_lt :
          F + ε * S < α := by
        have hEq : F + ε * S = α - ε := by
          linarith
        rw [hEq]
        linarith
      have hsum_eq :
          ∑ i : Fin k, ((fStrict i x).toReal + ε) * lamStrict i + gSupport x = F + ε * S := by
        calc
          ∑ i : Fin k, ((fStrict i x).toReal + ε) * lamStrict i + gSupport x
              = (∑ i : Fin k, ((fStrict i x).toReal * lamStrict i + ε * lamStrict i)) +
                  gSupport x := by
                    refine congrArg (fun t : ℝ => t + gSupport x) ?_
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    ring
          _ = (∑ i : Fin k, (fStrict i x).toReal * lamStrict i) + ∑ i : Fin k, ε * lamStrict i +
                gSupport x := by
                  rw [Finset.sum_add_distrib]
          _ = (∑ i : Fin k, lamStrict i * (fStrict i x).toReal) +
                (∑ i : Fin k, ε * lamStrict i) + gSupport x := by
                  congr 2
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  ring
          _ = (∑ i : Fin k, lamStrict i * (fStrict i x).toReal) + ε * (∑ i : Fin k, lamStrict i) +
                gSupport x := by
                  rw [Finset.mul_sum]
          _ = F + ε * S := by
                dsimp [F, S]
                ring
      have : α < α := by
        calc
          α ≤ z ⬝ᵥ b := hsep_z
          _ = ∑ i : Fin k, ((fStrict i x).toReal + ε) * lamStrict i + gSupport x := hz_dot
          _ = F + ε * S := hsum_eq
          _ < α := hF_eps_lt
      exact lt_irrefl _ this
    have hsum_eq :
        ∑ q : Fin (k + 1), lAug q * (fAug q x).toReal = F := by
      rw [Fin.sum_univ_add]
      simp [lAug, fAug, F, lamStrict, mul_comm, mul_left_comm, mul_assoc]
    have : 0 ≤ F := hF_nonneg
    simpa [hsum_eq]
  have hriEAug :
      ∀ x ∈ euclideanRelativeInterior_fin n C,
        (0 : EReal) ≤ ∑ q : Fin (k + 1), ((lAug q : ℝ) : EReal) * fAug q x :=
    weightedSum_nonneg_of_toReal_on
      (euclideanRelativeInterior_fin n C) fAug hfAug hdomAug lAug hriRealAug
  have hCne : C.Nonempty := by
    rcases hAllShiftedPrimal 1 (by norm_num) with ⟨x, hxC, _hxStrict, _hxAffine⟩
    exact ⟨x, hxC⟩
  have hlAug_nonneg : ∀ q : Fin (k + 1), 0 ≤ lAug q := by
    intro q
    refine Fin.addCases ?_ ?_ q
    · intro i
      simpa [lAug] using hlStrict_nonneg i
    · intro j
      have hj0 : j = (0 : Fin 1) := Subsingleton.elim j 0
      subst hj0
      simp [lAug]
  have hglobalAug :
      ∀ x, x ∈ C →
        (0 : EReal) ≤ ∑ q : Fin (k + 1), ((lAug q : ℝ) : EReal) * fAug q x :=
    weightedSum_nonneg_on_of_on_relativeInterior
      C hC hCne fAug hfAug hdomAug lAug hlAug_nonneg hriEAug
  have hglobal :
      ∀ x, x ∈ C →
        (0 : EReal) ≤
          (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
            ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) := by
    intro x hxC
    have hgSupportE :
        ((gSupport x : ℝ) : EReal) =
          ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) := by
      calc
        ((gSupport x : ℝ) : EReal)
            = (((∑ j : Fin l, lamAffine j * fAffine j x : ℝ) : ℝ) : EReal) := by
                rw [hgSupport x]
        _ = ∑ j : Fin l, (((lamAffine j * fAffine j x : ℝ) : EReal)) := by
              exact ereal_coe_sum
                (s := (Finset.univ : Finset (Fin l)))
                (φ := fun j : Fin l => lamAffine j * fAffine j x)
        _ = ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [EReal.coe_mul, mul_assoc]
    have haug := hglobalAug x hxC
    rw [Fin.sum_univ_add] at haug
    simpa [lAug, fAug, lamStrict, hgSupportE, add_assoc] using haug
  have hStrict_nonzero : ∃ i : Fin k, lamStrict i ≠ 0 := by
    by_contra hNoStrict
    have hLamStrictZero : lamStrict = 0 := by
      funext i
      by_contra hi
      exact hNoStrict ⟨i, hi⟩
    rcases hFeasRi with ⟨x0, hx0ri, hx0Affine⟩
    have hx0C : x0 ∈ C := intrinsicInterior_subset (by simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior] using hx0ri)
    have hgSupport_nonneg_on_C : ∀ x, x ∈ C → 0 ≤ gSupport x := by
      intro x hxC
      have hglob := hglobal x hxC
      have hgSupportE :
          ((gSupport x : ℝ) : EReal) =
            ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) := by
        calc
          ((gSupport x : ℝ) : EReal)
              = (((∑ j : Fin l, lamAffine j * fAffine j x : ℝ) : ℝ) : EReal) := by
                  rw [hgSupport x]
          _ = ∑ j : Fin l, (((lamAffine j * fAffine j x : ℝ) : EReal)) := by
                exact ereal_coe_sum
                  (s := (Finset.univ : Finset (Fin l)))
                  (φ := fun j : Fin l => lamAffine j * fAffine j x)
          _ = ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simp [EReal.coe_mul]
      have hglob' : (0 : EReal) ≤ ((gSupport x : ℝ) : EReal) := by
        calc
          (0 : EReal)
              ≤ ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) := by
                  simpa [hLamStrictZero] using hglob
          _ = ((gSupport x : ℝ) : EReal) := hgSupportE.symm
      simpa using hglob'
    have hgSupport_nonpos_x0 : gSupport x0 ≤ 0 := by
      rw [hgSupport x0]
      refine Finset.sum_nonpos ?_
      intro j hj
      exact mul_nonpos_of_nonneg_of_nonpos (hlAffine_nonneg j) (hx0Affine j)
    have hgSupport_x0_eq : gSupport x0 = 0 :=
      le_antisymm hgSupport_nonpos_x0 (hgSupport_nonneg_on_C x0 hx0C)
    have hgSupport_zero_on_C : ∀ x, x ∈ C → gSupport x = 0 :=
      affine_eq_zero_on_of_ri
        C x0 hx0ri gSupport hgSupport_nonneg_on_C hgSupport_x0_eq
    have hα_le_zero : α ≤ 0 := by
      rcases hC₁ne with ⟨z0, hz0mem⟩
      have hz0mem' : z0 ∈ C₁ := hz0mem
      rcases hz0mem with ⟨x, hxC, _hxStrict, hxAffineEq⟩
      have hb_strict_zero : ∀ i : Fin k, b (Fin.castAdd l i) = 0 := by
        intro i
        simpa [lamStrict] using congrArg (fun f : Fin k → ℝ => f i) hLamStrictZero
      have hz0_dot_zero : z0 ⬝ᵥ b = 0 := by
        rw [dotProduct, Fin.sum_univ_add]
        have hstrict :
            ∑ i : Fin k, z0 (Fin.castAdd l i) * b (Fin.castAdd l i) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro i hi
          simp [hb_strict_zero i]
        have haff :
            ∑ j : Fin l, z0 (Fin.natAdd k j) * b (Fin.natAdd k j) = 0 := by
          calc
            ∑ j : Fin l, z0 (Fin.natAdd k j) * b (Fin.natAdd k j)
                = ∑ j : Fin l, lamAffine j * fAffine j x := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    rw [← hxAffineEq j]
                    simp [lamAffine, mul_comm]
            _ = gSupport x := by rw [hgSupport x]
            _ = 0 := hgSupport_zero_on_C x hxC
        simpa [hstrict, haff]
      exact by
        calc
          α ≤ z0 ⬝ᵥ b := hC₁_lower z0 hz0mem'
          _ = 0 := hz0_dot_zero
    have hα_eq_zero : α = 0 := le_antisymm hα_le_zero hα_nonneg
    have hC₁_subsetH : C₁ ⊆ H := by
      intro z hz
      rcases hz with ⟨x, hxC, _hxStrict, hxAffineEq⟩
      rw [hHdef]
      have hb_strict_zero : ∀ i : Fin k, b (Fin.castAdd l i) = 0 := by
        intro i
        simpa [lamStrict] using congrArg (fun f : Fin k → ℝ => f i) hLamStrictZero
      have hz_dot_zero : z ⬝ᵥ b = 0 := by
        rw [dotProduct, Fin.sum_univ_add]
        have hstrict :
            ∑ i : Fin k, z (Fin.castAdd l i) * b (Fin.castAdd l i) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro i hi
          simp [hb_strict_zero i]
        have haff :
            ∑ j : Fin l, z (Fin.natAdd k j) * b (Fin.natAdd k j) = 0 := by
          calc
            ∑ j : Fin l, z (Fin.natAdd k j) * b (Fin.natAdd k j)
                = ∑ j : Fin l, lamAffine j * fAffine j x := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    rw [← hxAffineEq j]
                    simp [lamAffine, mul_comm]
            _ = gSupport x := by rw [hgSupport x]
            _ = 0 := hgSupport_zero_on_C x hxC
        simpa [hstrict, haff]
      simpa [hα_eq_zero] using hz_dot_zero
    exact hC₁_not_subsetH hC₁_subsetH
  exact ⟨lamStrict, lamAffine, hlStrict_nonneg, hlAffine_nonneg, hStrict_nonzero, hglobal⟩

/-- A given implication from nonnegative support to a contradiction with zero nonmembership holds in
the all-shifts setting. -/
private theorem support_contradiction_from_hypothesis
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (_hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (_hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ j : Fin l, fAffine j x ≤ 0)
    (_hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x < ε))
    (_hNotPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0)))
    (_hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (_hUconv : Convex ℝ U)
    (_hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (lamAffineSupport : Fin l → ℝ)
    (_hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (hExternalDependencyBridge :
      (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
        ((fun _ : Fin l => (0 : ℝ)) ∉ U) → False) :
    (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
      ((fun _ : Fin l => (0 : ℝ)) ∉ U) → False := by
  exact hExternalDependencyBridge


/-- If nonnegative support on the upper image implies zero membership, a nonnegative support proves
that zero belongs to the image. -/
private theorem zero_mem_of_support_implication
    {l : ℕ}
    (U : Set (Fin l → ℝ))
    (_hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (_hUconv : Convex ℝ U)
    (_hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (lamAffineSupport : Fin l → ℝ)
    (hSupport_nonneg_on_U :
      ∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j)
    (hSupportNonneg_to_zeroMemU :
      (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
        (fun _ : Fin l => (0 : ℝ)) ∈ U) :
    (fun _ : Fin l => (0 : ℝ)) ∈ U := by
  exact hSupportNonneg_to_zeroMemU hSupport_nonneg_on_U


/-- If nonnegative support contradicts zero nonmembership, zero belongs to the upper image. -/
private theorem zero_mem_of_support_contradiction
    {n k l : ℕ}
    (_C : Set (Fin n → ℝ))
    (_fStrict : Fin k → (Fin n → ℝ) → EReal)
    (_fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (_hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ _C ∧ (∀ i : Fin k, _fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, _fAffine j x ≤ u j)})
    (_hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n _C ∧ ∀ j : Fin l, _fAffine j x ≤ 0)
    (_hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ _C ∧ (∀ i : Fin k, _fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, _fAffine j x < ε))
    (_hNotPrimal :
      ¬ (∃ x, x ∈ _C ∧ (∀ i : Fin k, _fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, _fAffine j x ≤ 0)))
    (_hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (_hUconv : Convex ℝ U)
    (_hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (lamAffineSupport : Fin l → ℝ)
    (_hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (hExternalDependencyBridge :
      (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
        ((fun _ : Fin l => (0 : ℝ)) ∉ U) → False) :
    (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
      (fun _ : Fin l => (0 : ℝ)) ∈ U := by
  intro hsupport
  by_contra hzero
  exact hExternalDependencyBridge hsupport hzero


/-- An implication from nonnegative support to zero membership rules out zero nonmembership under
nonnegative support. -/
private theorem support_contradiction_of_zero_mem_implication
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (_hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (_hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ j : Fin l, fAffine j x ≤ 0)
    (_hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x < ε))
    (_hNotPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0)))
    (_hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (_hUconv : Convex ℝ U)
    (_hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (lamAffineSupport : Fin l → ℝ)
    (_hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (hSection20Specialization :
      (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
        (fun _ : Fin l => (0 : ℝ)) ∈ U) :
    (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
      ((fun _ : Fin l => (0 : ℝ)) ∉ U) → False := by
  exact fun hsupport hzero => hzero (hSection20Specialization hsupport)


/-- Nonnegativity of the weighted affine support on the base set extends to the upper image, where the
stipulated implication yields zero membership. -/
private theorem zero_mem_of_affine_support_implication
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (hUconv : Convex ℝ U)
    (hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (lamAffineSupport : Fin l → ℝ)
    (hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hgSupport : ∀ x : Fin n → ℝ, gSupport x = ∑ j : Fin l, lamAffineSupport j * fAffine j x)
    (hgSupport_nonneg_on_C : ∀ x, x ∈ C → 0 ≤ gSupport x)
    (hSupportNonneg_to_zeroMemU :
      (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
        (fun _ : Fin l => (0 : ℝ)) ∈ U) :
    (fun _ : Fin l => (0 : ℝ)) ∈ U := by
  -- Transfer the nonnegative weighted bound to the upper image.
  have hSupport_nonneg_on_U :
      ∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j :=
    ConvexInequality.affineSupport_nonneg_on_strictUpperImage
      C fStrict fAffine U hU_def lamAffineSupport hlamAffineSupport_nonneg
      gSupport hgSupport hgSupport_nonneg_on_C
  -- Apply the external closure-support bridge at this single adapter site.
  exact zero_mem_of_support_implication
    U hzeroMemClosureU hUconv hUupper lamAffineSupport hSupport_nonneg_on_U
    hSupportNonneg_to_zeroMemU

/-- Nonnegativity of the weighted affine support on the base set gives zero membership when
nonnegative support on the upper image contradicts zero nonmembership. -/
private theorem zero_mem_of_affine_support_contradiction
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ j : Fin l, fAffine j x ≤ 0)
    (hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x < ε))
    (hNotPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0)))
    (hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (hUconv : Convex ℝ U)
    (hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (lamAffineSupport : Fin l → ℝ)
    (hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hgSupport : ∀ x : Fin n → ℝ, gSupport x = ∑ j : Fin l, lamAffineSupport j * fAffine j x)
    (hExternalDependencyBridge :
      (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
        ((fun _ : Fin l => (0 : ℝ)) ∉ U) → False) :
    (∀ x, x ∈ C → 0 ≤ gSupport x) →
      (fun _ : Fin l => (0 : ℝ)) ∈ U := by
  intro hgSupport_nonneg_on_C
  apply zero_mem_of_affine_support_implication C fStrict fAffine U hU_def hzeroMemClosureU
    hUconv hUupper lamAffineSupport hlamAffineSupport_nonneg gSupport hgSupport hgSupport_nonneg_on_C
  intro hsupport
  by_contra hzero
  exact hExternalDependencyBridge hsupport hzero

/-- When nonnegative support forces zero membership, an affine combination nonnegative on the base set
contradicts zero nonmembership. -/
private theorem false_of_affine_support_and_zero_not_mem
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ j : Fin l, fAffine j x ≤ 0)
    (hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x < ε))
    (hNotPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0)))
    (hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (hUconv : Convex ℝ U)
    (hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (lamAffineSupport : Fin l → ℝ)
    (hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hgSupport : ∀ x : Fin n → ℝ, gSupport x = ∑ j : Fin l, lamAffineSupport j * fAffine j x)
    (hExternalDependencyBridge :
      (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j) →
        ((fun _ : Fin l => (0 : ℝ)) ∉ U) → False)
    (hgSupport_nonneg_on_C :
      ∀ x, x ∈ C → 0 ≤ ∑ j : Fin l, lamAffineSupport j * fAffine j x)
    (hzeroNotMemU : (fun _ : Fin l => (0 : ℝ)) ∉ U) :
    False := by
  -- Consume the external dependency-level bridge as a callback to deduce `0 ∈ U`,
  -- then contradict the temporary non-membership premise.
  have hzeroMemU : (fun _ : Fin l => (0 : ℝ)) ∈ U :=
    zero_mem_of_affine_support_contradiction
      C fStrict fAffine U hU_def hFeasRi hAllShiftedPrimal hNotPrimal
      hzeroMemClosureU hUconv hUupper
      lamAffineSupport hlamAffineSupport_nonneg
      gSupport hgSupport hExternalDependencyBridge
      (by
        intro x hxC
        simpa [hgSupport x] using hgSupport_nonneg_on_C x hxC)
  exact hzeroNotMemU hzeroMemU

/-- For an infeasible mixed system with at least one constraint, a certificate comes from an
infeasible positive shift or from separating the mixed image when every positive shift is
feasible. -/
private theorem exists_mixedCertificate_of_infeasible_of_pos {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (hklPos : 0 < k + l)
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (hfStrict : ∀ i : Fin k,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (hdomStrict :
      ∀ i : Fin k,
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hAffine : ∀ j : Fin l, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g)
    (hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ j : Fin l, fAffine j x ≤ 0)
    (hNotPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0))) :
    ∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
      (∀ i : Fin k, 0 ≤ lamStrict i) ∧
        (∀ j : Fin l, 0 ≤ lamAffine j) ∧
          (∃ i : Fin k, lamStrict i ≠ 0) ∧
            (∀ x, x ∈ C →
              (0 : EReal) ≤
                (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                  ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
  -- split on existence of one shifted-dual witness instead of forcing it.
  by_cases hSomeShiftedDual :
      ∃ ε : ℝ, 0 < ε ∧
        (∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
          (∀ i : Fin k, 0 ≤ lamStrict i) ∧
            (∀ j : Fin l, 0 ≤ lamAffine j) ∧
              ((∃ i : Fin k, lamStrict i ≠ 0) ∨ (∃ j : Fin l, lamAffine j ≠ 0)) ∧
                (∀ x, x ∈ C →
                  (0 : EReal) ≤
                    (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                      ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) *
                        (((fAffine j x - ε : ℝ) : EReal))))
  · rcases hSomeShiftedDual with ⟨ε, hε, hShiftedDual⟩
    obtain ⟨x, hx, hweak⟩ := hFeasRi
    exact strictCertificate_of_shiftedCertificate C fStrict fAffine
      ⟨x, intrinsicInterior_subset (by simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior] using hx),
        hweak⟩ ε hε hShiftedDual
  · have hAllShiftedPrimal :
      ∀ ε : ℝ, 0 < ε →
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x < ε) := by
      intro ε hε
      have hconvAffine (j : Fin l) : ConvexOn ℝ Set.univ (fAffine j) := by
        obtain ⟨g, hg⟩ := hAffine j
        rw [hg]
        exact g.convexOn convex_univ
      have hAlt := xor_strictFeasible_lt_shift_weightedSum
        C hC hklPos fStrict hfStrict hdomStrict fAffine hconvAffine ε
      rw [xor_def] at hAlt
      rcases hAlt with hAlt | hAlt
      · exact hAlt.1
      · have hShiftedDual : ∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
            (∀ i : Fin k, 0 ≤ lamStrict i) ∧
              (∀ j : Fin l, 0 ≤ lamAffine j) ∧
                ((∃ i : Fin k, lamStrict i ≠ 0) ∨ (∃ j : Fin l, lamAffine j ≠ 0)) ∧
                  (∀ x, x ∈ C →
                    (0 : EReal) ≤
                      (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                        ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) *
                          (((fAffine j x - ε : ℝ) : EReal))) := hAlt.1
        have hSomeShiftedDual' :
            ∃ ε : ℝ, 0 < ε ∧
              (∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
                (∀ i : Fin k, 0 ≤ lamStrict i) ∧
                  (∀ j : Fin l, 0 ≤ lamAffine j) ∧
                    ((∃ i : Fin k, lamStrict i ≠ 0) ∨ (∃ j : Fin l, lamAffine j ≠ 0)) ∧
                      (∀ x, x ∈ C →
                        (0 : EReal) ≤
                          (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                            ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) *
                              (((fAffine j x - ε : ℝ) : EReal)))) := ⟨ε, hε, hShiftedDual⟩
        exact False.elim (hSomeShiftedDual hSomeShiftedDual')
    exact exists_mixedCertificate_of_all_shifts
      C hC fStrict hfStrict hdomStrict fAffine hAffine hFeasRi hAllShiftedPrimal hNotPrimal

/-- For a convex set, proper convex strict constraints finite on its relative interior, and affine
weak constraints feasible at a relative interior point, exactly one of mixed feasibility and a
nonnegative weighted-sum certificate with a nonzero strict multiplier holds. -/
theorem xor_mixedFeasible_weightedSum {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (hfStrict : ∀ i : Fin k,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (hdomStrict :
      ∀ i : Fin k,
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hAffine : ∀ j : Fin l, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g)
    (hFeasRi : ∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ j : Fin l, fAffine j x ≤ 0) :
    Xor
      (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0))
      (∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
        (∀ i : Fin k, 0 ≤ lamStrict i) ∧
          (∀ j : Fin l, 0 ≤ lamAffine j) ∧
            (∃ i : Fin k, lamStrict i ≠ 0) ∧
              (∀ x, x ∈ C →
                (0 : EReal) ≤
                  (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                    ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal))) := by
  -- split first on primal feasibility; then use the dedicated
  -- branch lemma for `¬primal`, with a separate `k + l = 0` contradiction branch.
  rw [xor_def]
  by_cases hPrimal :
      ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0)
  · left
    refine ⟨hPrimal, ?_⟩
    -- Any candidate dual certificate contradicts the strict primal witness.
    intro hDual
    exact not_mixedFeasible_of_weightedSum_certificate C fStrict fAffine hPrimal hDual
  · right
    refine ⟨?_, hPrimal⟩
    -- If `k + l > 0`, invoke the full `¬primal` branch argument.
    by_cases hklPos : 0 < k + l
    · exact exists_mixedCertificate_of_infeasible_of_pos
        C hC hklPos fStrict hfStrict hdomStrict fAffine hAffine hFeasRi hPrimal
    · -- If `k + l = 0`, the `ri`-feasible affine witness already gives primal feasibility,
      -- contradicting `hPrimal`.
      have hklZero : k + l = 0 := Nat.eq_zero_of_not_pos hklPos
      obtain ⟨x, hxri, hxAffine⟩ := hFeasRi
      have hk : k = 0 := (Nat.add_eq_zero_iff.mp hklZero).1
      subst k
      exact False.elim (hPrimal ⟨x,
        intrinsicInterior_subset (by simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior] using hxri),
        fun i => Fin.elim0 i, hxAffine⟩)

end ConvexInequality
