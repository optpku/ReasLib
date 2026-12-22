/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.FaceDimension
public import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron
public import ReasLib.Optimization.IntegerProgramming.SplitClosure

import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Optimization.Constraints.ExposedFace
import ReasLib.Optimization.IntegerProgramming.SplitDisjunction
import ReasLib.Optimization.LinearProgramming.Duality
import all ReasLib.Optimization.LinearProgramming

/-!
# Polyhedral split hulls and split closures

A split hull of a polyhedron is polyhedral. When both branches are nonempty and
have finite generating sets modulo recession, the split hull is the convex hull
of the combined generators plus the recession cone of the original polyhedron.

A split with a nonzero normal shrinks a polyhedron exactly when its open strip
contains a minimal face. The pure-integer split closure of a rational polyhedron
is a proper subset exactly when the polyhedron is nonintegral.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.
-/

open scoped IntegerVectorNotation Matrix Pointwise SplitHullNotation
open LinearProgramming ReasLib.Optimization.IntegerProgramming

public section

variable {n : ℕ}

/-- The split hull of a polyhedron is again a polyhedron. -/
theorem is_polyhedron.split_hull
    {P : Set (Fin n → ℝ)}
    (hP_polyhedron : is_polyhedron P)
    (π : Fin n → ℤ)
    (π0 : ℤ) :
    is_polyhedron (P^(π, π0)) := by
  rcases hP_polyhedron with ⟨m, A, b, rfl⟩
  simpa [split_hull, split_branch_lower, split_branch_upper, Int.realDotProduct,
    split_polyhedron_left, split_polyhedron_right] using!
    convexHull_split_polyhedra_is_polyhedron
      A b (fun j : Fin n ↦ (π j : ℝ)) (π0 : ℝ) ((π0 : ℝ) + 1)

/-- If both split branches of a polyhedron are nonempty, every recession direction of the
polyhedron is a recession direction of its split hull. -/
lemma mem_recessionCone_split_hull_of_branches_nonempty
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (hPi1_nonempty : (split_branch_lower P π π0).Nonempty)
    (hPi2_nonempty : (split_branch_upper P π π0).Nonempty)
    {r : Fin n → ℝ}
    (hr : r ∈ recessionCone ℝ P) :
    r ∈ recessionCone ℝ (P^(π, π0)) := by
  let L : Set (Fin n → ℝ) := split_branch_lower P π π0
  let U : Set (Fin n → ℝ) := split_branch_upper P π π0
  have hL_convex : Convex ℝ L := by
    simpa [L] using convex_split_branch_lower P hP_polyhedron.convex π π0
  have hU_convex : Convex ℝ U := by
    simpa [U] using convex_split_branch_upper P hP_polyhedron.convex π π0
  rw [mem_recessionCone_iff]
  intro x hxHull a ha
  have hs : a • r ∈ recessionCone ℝ P := smul_mem_recessionCone hr ha
  have hx_join : x ∈ convexJoin ℝ L U := by
    have hx_union : x ∈ convexHull ℝ (L ∪ U) := by
      simpa [split_hull, L, U] using hxHull
    rw [hL_convex.convexHull_union hU_convex hPi1_nonempty hPi2_nonempty] at hx_union
    exact hx_union
  rcases mem_convexJoin.mp hx_join with ⟨q1, hq1, q2, hq2, hseg⟩
  have hq1P : q1 ∈ P := (mem_split_branch_lower_iff.mp hq1).1
  have hq2P : q2 ∈ P := (mem_split_branch_upper_iff.mp hq2).1
  rw [segment_eq_image_lineMap] at hseg
  rcases hseg with ⟨t, ht, rfl⟩
  have hconvHull :
      Convex ℝ (convexHull ℝ (L ∪ U)) := convex_convexHull ℝ _
  by_cases hs_zero : Int.realDotProduct π (a • r) = 0
  · -- When the split functional is constant along the recession step, both branches remain stable.
    have hq1sL : q1 + a • r ∈ L := by
      have hq1sP : q1 + a • r ∈ P := (mem_recessionCone_iff.mp hr) hq1P a ha
      refine (mem_split_branch_lower_iff).2 ⟨hq1sP, ?_⟩
      have hs_zero' : a * Int.realDotProduct π r = 0 := by
        simpa [Int.realDotProduct, dotProduct_smul, smul_eq_mul] using hs_zero
      rw [Int.realDotProduct_add_smul, hs_zero']
      simpa using (mem_split_branch_lower_iff.mp hq1).2
    have hq2sU : q2 + a • r ∈ U := by
      have hq2sP : q2 + a • r ∈ P := (mem_recessionCone_iff.mp hr) hq2P a ha
      refine (mem_split_branch_upper_iff).2 ⟨hq2sP, ?_⟩
      have hs_zero' : a * Int.realDotProduct π r = 0 := by
        simpa [Int.realDotProduct, dotProduct_smul, smul_eq_mul] using hs_zero
      rw [Int.realDotProduct_add_smul, hs_zero']
      simpa using (mem_split_branch_upper_iff.mp hq2).2
    have hline :
        AffineMap.lineMap (q1 + a • r) (q2 + a • r) t =
          AffineMap.lineMap q1 q2 t + a • r := by
      ext i
      simp [AffineMap.lineMap_apply_module]
      ring
    rw [split_hull, ← hline]
    have h1 : q1 + a • r ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inl hq1sL)
    have h2 : q2 + a • r ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inr hq2sU)
    simpa [AffineMap.lineMap_apply_module] using
      hconvHull h1 h2 (sub_nonneg.mpr ht.2) ht.1 (by linarith)
  · by_cases hs_neg : Int.realDotProduct π (a • r) < 0
    · by_cases ht_one : t = 1
      · -- If the convex combination is already on the upper branch, move it far enough to hit the
        -- lower branch and recover the translated point on the resulting segment.
        have hq_eq : AffineMap.lineMap q1 q2 t = q2 := by simp [ht_one]
        let β : ℝ := (Int.realDotProduct π q2 - (π0 : ℝ)) / (-Int.realDotProduct π (a • r)) + 1
        have hβ_ge_one : 1 ≤ β := by
          dsimp [β]
          have hnum_nonneg : 0 ≤ Int.realDotProduct π q2 - (π0 : ℝ) := by
            have hupper := (mem_split_branch_upper_iff.mp hq2).2
            linarith
          have hden_pos : 0 < -Int.realDotProduct π (a • r) := by linarith
          have hfrac_nonneg :
              0 ≤ (Int.realDotProduct π q2 - (π0 : ℝ)) / (-Int.realDotProduct π (a • r)) := by
            exact div_nonneg hnum_nonneg hden_pos.le
          linarith
        have hβ_nonneg : 0 ≤ β := by linarith
        have hβ_ne : β ≠ 0 := by linarith [hβ_ge_one]
        have hq2βL : q2 + β • (a • r) ∈ L := by
          refine (mem_split_branch_lower_iff).2
            ⟨(mem_recessionCone_iff.mp hs) hq2P β hβ_nonneg, ?_⟩
          have hcalc :
              Int.realDotProduct π q2 + β * Int.realDotProduct π (a • r) = (π0 : ℝ) + Int.realDotProduct π (a • r) := by
            dsimp [β]
            field_simp [hs_zero]
            ring
          rw [show q2 + β • (a • r) = q2 + β • (a • r) by rfl, Int.realDotProduct_add_smul, hcalc]
          linarith
        have hparam : 1 - 1 / β ∈ Set.Icc (0 : ℝ) 1 := by
          constructor
          · have hdiv_le : 1 / β ≤ 1 := by
              field_simp [hβ_ne]
              nlinarith [hβ_ge_one]
            linarith
          · have hdiv_nonneg : 0 ≤ 1 / β := by positivity
            linarith
        have hline :
            AffineMap.lineMap (q2 + β • (a • r)) q2 (1 - 1 / β) = q2 + a • r := by
          ext i
          simp [AffineMap.lineMap_apply_module]
          field_simp [hβ_ne]
          ring
        rw [split_hull, hq_eq, ← hline]
        have h1 : q2 + β • (a • r) ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inl hq2βL)
        have h2 : q2 ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inr hq2)
        have hbetaInv_nonneg : 0 ≤ 1 / β := by positivity
        simpa [AffineMap.lineMap_apply_module] using
          hconvHull h1 h2 hbetaInv_nonneg hparam.1 (by linarith)
      · -- Otherwise the lower coefficient is positive, so one translated lower point absorbs the
        -- whole recession step.
        have ht_lt_one : t < 1 := lt_of_le_of_ne ht.2 ht_one
        let α : ℝ := 1 / (1 - t)
        have hα_nonneg : 0 ≤ α := by
          dsimp [α]
          positivity
        have hq1αL : q1 + α • (a • r) ∈ L := by
          refine (mem_split_branch_lower_iff).2
            ⟨(mem_recessionCone_iff.mp hs) hq1P α hα_nonneg, ?_⟩
          rw [Int.realDotProduct_add_smul]
          have hlower := (mem_split_branch_lower_iff.mp hq1).2
          have hmul_nonpos : α * Int.realDotProduct π (a • r) ≤ 0 := by
            have hs_le : Int.realDotProduct π (a • r) ≤ 0 := le_of_lt hs_neg
            exact mul_nonpos_of_nonneg_of_nonpos hα_nonneg hs_le
          linarith
        have hline :
            AffineMap.lineMap (q1 + α • (a • r)) q2 t =
              AffineMap.lineMap q1 q2 t + a • r := by
          ext i
          simp [AffineMap.lineMap_apply_module, α]
          field_simp [sub_ne_zero.mpr (ne_of_gt ht_lt_one)]
          ring
        rw [split_hull, ← hline]
        have h1 : q1 + α • (a • r) ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inl hq1αL)
        have h2 : q2 ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inr hq2)
        simpa [AffineMap.lineMap_apply_module] using
          hconvHull h1 h2 (sub_nonneg.mpr ht.2) ht.1 (by linarith)
    · have hs_pos : 0 < Int.realDotProduct π (a • r) := by
        have hs_le : 0 ≤ Int.realDotProduct π (a • r) := le_of_not_gt hs_neg
        have hs_zero' : (0 : ℝ) ≠ Int.realDotProduct π (a • r) := by
          intro hs_eq
          apply hs_zero
          simpa using hs_eq.symm
        exact lt_of_le_of_ne hs_le hs_zero'
      by_cases ht_zero : t = 0
      · -- If the convex combination is already on the lower branch, move it far enough to hit the
        -- upper branch and recover the translated point on the resulting segment.
        have hq_eq : AffineMap.lineMap q1 q2 t = q1 := by simp [ht_zero]
        let β : ℝ := (((π0 : ℝ) + 1) - Int.realDotProduct π q1) / Int.realDotProduct π (a • r) + 1
        have hβ_ge_one : 1 ≤ β := by
          dsimp [β]
          have hnum_nonneg : 0 ≤ ((π0 : ℝ) + 1) - Int.realDotProduct π q1 := by
            have hlower := (mem_split_branch_lower_iff.mp hq1).2
            linarith
          have hfrac_nonneg :
              0 ≤ (((π0 : ℝ) + 1) - Int.realDotProduct π q1) / Int.realDotProduct π (a • r) := by
            exact div_nonneg hnum_nonneg hs_pos.le
          linarith
        have hβ_nonneg : 0 ≤ β := by linarith
        have hβ_ne : β ≠ 0 := by linarith [hβ_ge_one]
        have hq1βU : q1 + β • (a • r) ∈ U := by
          refine (mem_split_branch_upper_iff).2
            ⟨(mem_recessionCone_iff.mp hs) hq1P β hβ_nonneg, ?_⟩
          have hcalc :
              Int.realDotProduct π q1 + β * Int.realDotProduct π (a • r) = (π0 : ℝ) + 1 + Int.realDotProduct π (a • r) := by
            dsimp [β]
            field_simp [hs_zero]
            ring
          rw [Int.realDotProduct_add_smul, hcalc]
          linarith
        have hparam : (1 / β : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          constructor
          · positivity
          · field_simp [hβ_ne]
            nlinarith [hβ_ge_one]
        have hline :
            AffineMap.lineMap q1 (q1 + β • (a • r)) (1 / β) = q1 + a • r := by
          ext i
          simp [AffineMap.lineMap_apply_module]
          field_simp [hβ_ne]
          ring
        rw [split_hull, hq_eq, ← hline]
        have h1 : q1 ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inl hq1)
        have h2 : q1 + β • (a • r) ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inr hq1βU)
        simpa [AffineMap.lineMap_apply_module] using
          hconvHull h1 h2 (sub_nonneg.mpr hparam.2) hparam.1 (by linarith)
      · -- Otherwise the upper coefficient is positive, so one translated upper point absorbs the
        -- whole recession step.
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (by simpa [eq_comm] using ht_zero)
        let α : ℝ := 1 / t
        have hα_nonneg : 0 ≤ α := by
          dsimp [α]
          positivity
        have hq2αU : q2 + α • (a • r) ∈ U := by
          refine (mem_split_branch_upper_iff).2
            ⟨(mem_recessionCone_iff.mp hs) hq2P α hα_nonneg, ?_⟩
          rw [Int.realDotProduct_add_smul]
          have hupper := (mem_split_branch_upper_iff.mp hq2).2
          have hmul_nonneg : 0 ≤ α * Int.realDotProduct π (a • r) := by
            exact mul_nonneg hα_nonneg hs_pos.le
          linarith
        have hline :
            AffineMap.lineMap q1 (q2 + α • (a • r)) t =
              AffineMap.lineMap q1 q2 t + a • r := by
          ext i
          simp [AffineMap.lineMap_apply_module, α]
          field_simp [ne_of_gt ht_pos]
          ring
        rw [split_hull, ← hline]
        have h1 : q1 ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inl hq1)
        have h2 : q2 + α • (a • r) ∈ convexHull ℝ (L ∪ U) := subset_convexHull ℝ _ (Or.inr hq2αU)
        simpa [AffineMap.lineMap_apply_module] using
          hconvHull h1 h2 (sub_nonneg.mpr ht.2) ht.1 (by linarith)

/-- Let `P` be a polyhedron and let `(π, π₀)` be a split with nonzero normal. If its two
nonempty branches have decompositions `Π₁ = conv(V₁) + rec(Π₁)` and
`Π₂ = conv(V₂) + rec(Π₂)` with finite generator sets, then the split hull is
`conv(V₁ ∪ V₂) + rec(P)`. -/
theorem split_hull_eq_convexHull_union_add_recessionCone
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (_hπ : π ≠ 0)
    (hPi1_nonempty : (split_branch_lower P π π0).Nonempty)
    (hPi2_nonempty : (split_branch_upper P π π0).Nonempty)
    (V1 V2 : Finset (Fin n → ℝ))
    (hPi1_repr :
      split_branch_lower P π π0 =
        convexHull ℝ (V1 : Set (Fin n → ℝ)) + recessionCone ℝ (split_branch_lower P π π0))
    (hPi2_repr :
      split_branch_upper P π π0 =
        convexHull ℝ (V2 : Set (Fin n → ℝ)) + recessionCone ℝ (split_branch_upper P π π0)) :
    P^(π, π0) =
      convexHull ℝ ((V1 ∪ V2 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) +
        recessionCone ℝ P := by
  classical
  rcases hP_polyhedron with ⟨m, A, b, rfl⟩
  let L : Set (Fin n → ℝ) := split_branch_lower (primal_feasible_region A b) π π0
  let U : Set (Fin n → ℝ) := split_branch_upper (primal_feasible_region A b) π π0
  let R : Set (Fin n → ℝ) := convexHull ℝ (((V1 ∪ V2 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) +
    recessionCone ℝ (primal_feasible_region A b)
  have hP_nonempty : (primal_feasible_region A b).Nonempty := by
    rcases hPi1_nonempty with ⟨x, hx⟩
    exact ⟨x, (mem_split_branch_lower_iff.mp hx).1⟩
  have hV1_union : (V1 : Set (Fin n → ℝ)) ⊆
      (((V1 ∪ V2 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
    intro v hv
    exact Finset.mem_union.mpr (Or.inl hv)
  have hV2_union : (V2 : Set (Fin n → ℝ)) ⊆
      (((V1 ∪ V2 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
    intro v hv
    exact Finset.mem_union.mpr (Or.inr hv)
  have hR_convex : Convex ℝ R :=
    (convex_convexHull ℝ _).add (recessionPointedCone ℝ (primal_feasible_region A b)).convex
  have hrecLower_mem :
      ∀ {r : Fin n → ℝ}, r ∈ recessionCone ℝ L → r ∈ recessionCone ℝ (primal_feasible_region A b) := by
    intro r hr
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
    change A *ᵥ r ≤ 0
    rcases hPi1_nonempty with ⟨x0, hx0⟩
    have hx0P : x0 ∈ primal_feasible_region A b := (mem_split_branch_lower_iff.mp hx0).1
    rw [mem_recessionCone_iff] at hr
    intro i
    by_contra hnot
    have hpos : 0 < (A *ᵥ r) i := lt_of_not_ge hnot
    let a : ℝ := (b i - (A *ᵥ x0) i + 1) / (A *ᵥ r) i
    have ha_nonneg : 0 ≤ a := by
      dsimp [a]
      have hx0_le : (A *ᵥ x0) i ≤ b i := hx0P i
      refine div_nonneg ?_ hpos.le
      linarith
    have hxa : x0 + a • r ∈ L := hr hx0 a ha_nonneg
    have hrow : (A *ᵥ x0) i + a * (A *ᵥ r) i ≤ b i := by
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using
        (mem_split_branch_lower_iff.mp hxa).1 i
    have ha_mul : a * (A *ᵥ r) i = b i - (A *ᵥ x0) i + 1 := by
      dsimp [a]
      field_simp [hpos.ne']
    linarith
  have hrecUpper_mem :
      ∀ {r : Fin n → ℝ}, r ∈ recessionCone ℝ U → r ∈ recessionCone ℝ (primal_feasible_region A b) := by
    intro r hr
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
    change A *ᵥ r ≤ 0
    rcases hPi2_nonempty with ⟨x0, hx0⟩
    have hx0P : x0 ∈ primal_feasible_region A b := (mem_split_branch_upper_iff.mp hx0).1
    rw [mem_recessionCone_iff] at hr
    intro i
    by_contra hnot
    have hpos : 0 < (A *ᵥ r) i := lt_of_not_ge hnot
    let a : ℝ := (b i - (A *ᵥ x0) i + 1) / (A *ᵥ r) i
    have ha_nonneg : 0 ≤ a := by
      dsimp [a]
      have hx0_le : (A *ᵥ x0) i ≤ b i := hx0P i
      refine div_nonneg ?_ hpos.le
      linarith
    have hxa : x0 + a • r ∈ U := hr hx0 a ha_nonneg
    have hrow : (A *ᵥ x0) i + a * (A *ᵥ r) i ≤ b i := by
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using
        (mem_split_branch_upper_iff.mp hxa).1 i
    have ha_mul : a * (A *ᵥ r) i = b i - (A *ᵥ x0) i + 1 := by
      dsimp [a]
      field_simp [hpos.ne']
    linarith
  refine subset_antisymm ?_ ?_
  · -- First place each split branch inside the target `conv(V₁ ∪ V₂) + rec(P)` and then lift
    -- that inclusion to the split hull by convexity.
    refine convexHull_min ?_ hR_convex
    intro x hx
    rcases hx with hx | hx
    · rw [hPi1_repr, Set.mem_add] at hx
      rcases hx with ⟨q, hq, r, hr, rfl⟩
      rw [Set.mem_add]
      exact ⟨q, convexHull_mono hV1_union hq, r, hrecLower_mem hr, rfl⟩
    · rw [hPi2_repr, Set.mem_add] at hx
      rcases hx with ⟨q, hq, r, hr, rfl⟩
      rw [Set.mem_add]
      exact ⟨q, convexHull_mono hV2_union hq, r, hrecUpper_mem hr, rfl⟩
  · intro x hx
    rw [Set.mem_add] at hx
    obtain ⟨q, hq, r, hr, rfl⟩ := hx
    have hqHull : q ∈ (primal_feasible_region A b)^(π, π0) := by
      rw [split_hull]
      refine convexHull_min ?_ (convex_convexHull ℝ _) hq
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · apply subset_convexHull ℝ _
        left
        rw [hPi1_repr, Set.mem_add]
        exact ⟨v, subset_convexHull ℝ _ hv, 0, zero_mem_recessionCone, by simp⟩
      · apply subset_convexHull ℝ _
        right
        rw [hPi2_repr, Set.mem_add]
        exact ⟨v, subset_convexHull ℝ _ hv, 0, zero_mem_recessionCone, by simp⟩
    have hrHull := mem_recessionCone_split_hull_of_branches_nonempty
      (primal_feasible_region A b) ⟨m, A, b, rfl⟩ π π0 hPi1_nonempty hPi2_nonempty hr
    simpa using (mem_recessionCone_iff.mp hrHull) hqHull 1 zero_le_one

/-- If a point of a polyhedron is outside its split hull, some nonempty exposed face of the
polyhedron lies wholly in the open split strip. -/
lemma exists_exposedFace_subset_split_strip_of_not_mem_split_hull
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (_hπ : π ≠ 0)
    {x : Fin n → ℝ}
    (hxP : x ∈ P)
    (hx_not_splitHull : x ∉ P^(π, π0)) :
    ∃ E : Set (Fin n → ℝ), E.Nonempty ∧ IsExposed ℝ P E ∧ E ⊆ split_strip π π0 := by
  classical
  rcases hP_polyhedron with ⟨m, A, b, rfl⟩
  have hP_nonempty : (primal_feasible_region A b).Nonempty := ⟨x, hxP⟩
  have hx_strip : x ∈ split_strip π π0 := by
    -- The witness already lies strictly between the two split hyperplanes.
    exact mem_split_strip_of_not_mem_split_hull hxP hx_not_splitHull
  let L : Set (Fin n → ℝ) := split_branch_lower (primal_feasible_region A b) π π0
  let U : Set (Fin n → ℝ) := split_branch_upper (primal_feasible_region A b) π π0
  by_cases hL_empty : L = ∅
  · let c : Fin n → ℝ := fun j ↦ -((π j : ℝ))
    have hvalid : is_valid_inequality (primal_feasible_region A b) c (-(π0 : ℝ)) := by
      apply is_valid_inequality_iff.mpr
      intro y hyP
      have hy_not_lower : ¬ Int.realDotProduct π y ≤ (π0 : ℝ) := by
        intro hyLower
        have hyLowerMem : y ∈ L := (mem_split_branch_lower_iff).2 ⟨hyP, hyLower⟩
        simp [L, hL_empty] at hyLowerMem
      change (-(fun j ↦ (π j : ℝ))) ⬝ᵥ y ≤ -(π0 : ℝ)
      rw [neg_dotProduct, ← Int.realDotProduct]
      linarith
    have hDual_nonempty : Set.Nonempty (dual_feasible_region A c) := by
      refine
        (dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions A c).2 ?_
      intro r hrA
      have hrP : r ∈ recessionCone ℝ (primal_feasible_region A b) := by
        rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
        exact hrA
      exact validIneq_nonpositive_on_recessionCone hP_nonempty hvalid hrP
    obtain ⟨xStar, hxStar, hGreatest⟩ :=
      linear_programming_duality_primal_optimum_exists A b c
        hP_nonempty hDual_nonempty
    let E : Set (Fin n → ℝ) := face_set (primal_feasible_region A b) c (c ⬝ᵥ xStar)
    have hE_nonempty : E.Nonempty := by
      refine ⟨xStar, ?_⟩
      exact (mem_face_set_iff).2 ⟨hxStar, rfl⟩
    have hE_exposed : IsExposed ℝ (primal_feasible_region A b) E := by
      -- The maximizing equality set of a valid inequality is exposed.
      simpa [E] using isExposed_face_set_of_valid_inequality
        (P := primal_feasible_region A b) (c := c) (δ := c ⬝ᵥ xStar)
        (by
          apply is_valid_inequality_iff.mpr
          intro y hyP
          exact hGreatest.2 ⟨y, hyP, rfl⟩)
    have hE_strip : E ⊆ split_strip π π0 := by
      intro y hyE
      rcases mem_face_set_iff.mp hyE with ⟨hyP, hyEq⟩
      rw [mem_split_strip_iff]
      constructor
      · have hy_not_lower : ¬ Int.realDotProduct π y ≤ (π0 : ℝ) := by
          intro hyLower
          have hyLowerMem : y ∈ L := (mem_split_branch_lower_iff).2 ⟨hyP, hyLower⟩
          simp [L, hL_empty] at hyLowerMem
        exact lt_of_not_ge hy_not_lower
      · have hx_le : c ⬝ᵥ x ≤ c ⬝ᵥ xStar := hGreatest.2 ⟨x, hxP, rfl⟩
        change (-(fun j ↦ (π j : ℝ))) ⬝ᵥ x ≤ (-(fun j ↦ (π j : ℝ))) ⬝ᵥ xStar at hx_le
        change (-(fun j ↦ (π j : ℝ))) ⬝ᵥ y = (-(fun j ↦ (π j : ℝ))) ⬝ᵥ xStar at hyEq
        simp only [neg_dotProduct] at hx_le hyEq
        change -Int.realDotProduct π x ≤ -Int.realDotProduct π xStar at hx_le
        change -Int.realDotProduct π y = -Int.realDotProduct π xStar at hyEq
        have hy_le_x : Int.realDotProduct π y ≤ Int.realDotProduct π x := by linarith
        exact lt_of_le_of_lt hy_le_x (mem_split_strip_iff.mp hx_strip).2
    exact ⟨E, hE_nonempty, hE_exposed, hE_strip⟩
  · by_cases hU_empty : U = ∅
    · let c : Fin n → ℝ := fun j ↦ (π j : ℝ)
      have hvalid : is_valid_inequality (primal_feasible_region A b) c ((π0 : ℝ) + 1) := by
        apply is_valid_inequality_iff.mpr
        intro y hyP
        have hy_not_upper : ¬ (π0 : ℝ) + 1 ≤ Int.realDotProduct π y := by
          intro hyUpper
          have hyUpperMem : y ∈ U := (mem_split_branch_upper_iff).2 ⟨hyP, hyUpper⟩
          simp [U, hU_empty] at hyUpperMem
        change Int.realDotProduct π y ≤ (π0 : ℝ) + 1
        linarith
      have hDual_nonempty : Set.Nonempty (dual_feasible_region A c) := by
        refine
          (dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions A c).2 ?_
        intro r hrA
        have hrP : r ∈ recessionCone ℝ (primal_feasible_region A b) := by
          rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
          exact hrA
        exact validIneq_nonpositive_on_recessionCone hP_nonempty hvalid hrP
      obtain ⟨xStar, hxStar, hGreatest⟩ :=
        linear_programming_duality_primal_optimum_exists A b c
          hP_nonempty hDual_nonempty
      let E : Set (Fin n → ℝ) := face_set (primal_feasible_region A b) c (c ⬝ᵥ xStar)
      have hE_nonempty : E.Nonempty := by
        refine ⟨xStar, ?_⟩
        exact (mem_face_set_iff).2 ⟨hxStar, rfl⟩
      have hE_exposed : IsExposed ℝ (primal_feasible_region A b) E := by
        -- The maximizing equality set of a valid inequality is exposed.
        simpa [E] using isExposed_face_set_of_valid_inequality
          (P := primal_feasible_region A b) (c := c) (δ := c ⬝ᵥ xStar)
          (by
            apply is_valid_inequality_iff.mpr
            intro y hyP
            exact hGreatest.2 ⟨y, hyP, rfl⟩)
      have hE_strip : E ⊆ split_strip π π0 := by
        intro y hyE
        rcases mem_face_set_iff.mp hyE with ⟨hyP, hyEq⟩
        rw [mem_split_strip_iff]
        constructor
        · have hx_le : c ⬝ᵥ x ≤ c ⬝ᵥ xStar := hGreatest.2 ⟨x, hxP, rfl⟩
          change Int.realDotProduct π x ≤ Int.realDotProduct π xStar at hx_le
          change Int.realDotProduct π y = Int.realDotProduct π xStar at hyEq
          have hx_le_y : Int.realDotProduct π x ≤ Int.realDotProduct π y := by
            linarith
          exact lt_of_lt_of_le (mem_split_strip_iff.mp hx_strip).1 hx_le_y
        · have hy_not_upper : ¬ (π0 : ℝ) + 1 ≤ Int.realDotProduct π y := by
            intro hyUpper
            have hyUpperMem : y ∈ U := (mem_split_branch_upper_iff).2 ⟨hyP, hyUpper⟩
            simp [U, hU_empty] at hyUpperMem
          linarith
      exact ⟨E, hE_nonempty, hE_exposed, hE_strip⟩
    · have hQ_polyhedron : is_polyhedron ((primal_feasible_region A b)^(π, π0)) :=
        is_polyhedron.split_hull ⟨m, A, b, rfl⟩ π π0
      rcases is_polyhedron_iff.mp hQ_polyhedron with ⟨mQ, B, d, hQ_eq⟩
      have hx_not_Q : x ∉ primal_feasible_region B d := by
        rw [← hQ_eq]
        exact hx_not_splitHull
      have hx_violate : ∃ i : Fin mQ, d i < (B *ᵥ x) i := by
        have hx_not_le : ¬ B *ᵥ x ≤ d := by
          simpa [mem_primal_feasible_region_iff B d x] using! hx_not_Q
        simpa [Pi.le_def] using hx_not_le
      rcases hx_violate with ⟨i, hi_violate⟩
      let c : Fin n → ℝ := B i
      have hL_nonempty : L.Nonempty := Set.nonempty_iff_ne_empty.mpr hL_empty
      have hU_nonempty : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU_empty
      have hQ_nonempty : (primal_feasible_region B d).Nonempty := by
        rcases hL_nonempty with ⟨y, hy⟩
        have hyQ : y ∈ (primal_feasible_region A b)^(π, π0) := by
          rw [split_hull]
          exact subset_convexHull ℝ (L ∪ U) (Or.inl hy)
        exact ⟨y, by simpa [hQ_eq] using! hyQ⟩
      have hvalidQ : is_valid_inequality (primal_feasible_region B d) c (d i) := by
        apply is_valid_inequality_iff.mpr
        intro y hyQ
        exact hyQ i
      have hDual_nonempty : Set.Nonempty (dual_feasible_region A c) := by
        refine
          (dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions A c).2 ?_
        intro r hrA
        have hrP : r ∈ recessionCone ℝ (primal_feasible_region A b) := by
          rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
          exact hrA
        have hrQ : r ∈ recessionCone ℝ ((primal_feasible_region A b)^(π, π0)) :=
          mem_recessionCone_split_hull_of_branches_nonempty
            (primal_feasible_region A b) ⟨m, A, b, rfl⟩ π π0
            (by simpa [L] using hL_nonempty)
            (by simpa [U] using hU_nonempty)
            hrP
        have hrQ' : r ∈ recessionCone ℝ (primal_feasible_region B d) := by
          simpa [hQ_eq] using! hrQ
        exact validIneq_nonpositive_on_recessionCone hQ_nonempty hvalidQ hrQ'
      obtain ⟨xStar, hxStar, hGreatest⟩ :=
        linear_programming_duality_primal_optimum_exists A b c
          hP_nonempty hDual_nonempty
      let β : ℝ := c ⬝ᵥ xStar
      let E : Set (Fin n → ℝ) := face_set (primal_feasible_region A b) c β
      have hβ_gt : d i < β := by
        have hx_le : c ⬝ᵥ x ≤ β := hGreatest.2 ⟨x, hxP, rfl⟩
        have hx_row : c ⬝ᵥ x = (B *ᵥ x) i := by
          simp [c, Matrix.mulVec]
        linarith
      have hE_nonempty : E.Nonempty := by
        refine ⟨xStar, ?_⟩
        exact (mem_face_set_iff).2 ⟨hxStar, rfl⟩
      have hE_exposed : IsExposed ℝ (primal_feasible_region A b) E := by
        -- The maximizing equality set of the separating row objective is exposed.
        simpa [E, β] using isExposed_face_set_of_valid_inequality
          (P := primal_feasible_region A b) (c := c) (δ := β)
          (by
            apply is_valid_inequality_iff.mpr
            intro y hyP
            exact hGreatest.2 ⟨y, hyP, rfl⟩)
      have hE_disjoint :
          Disjoint E ((primal_feasible_region A b)^(π, π0)) := by
        rw [Set.disjoint_left]
        intro y hyE hyQ
        have hyEq : c ⬝ᵥ y = β := (mem_face_set_iff.mp hyE).2
        have hyQle : c ⬝ᵥ y ≤ d i := by
          have hyQ' : y ∈ primal_feasible_region B d := by simpa [hQ_eq] using! hyQ
          exact hyQ' i
        linarith
      have hE_subset : E ⊆ primal_feasible_region A b := by
        intro y hyE
        exact (mem_face_set_iff.mp hyE).1
      have hE_strip : E ⊆ split_strip π π0 :=
        subset_split_strip_of_disjoint_split_hull π π0 hE_subset hE_disjoint
      exact ⟨E, hE_nonempty, hE_exposed, hE_strip⟩

/-- The split hull of a polyhedron for a nonzero integer normal is a proper subset if and
only if a minimal face of the polyhedron lies wholly in the open split strip. -/
theorem split_hull_ssubset_iff_exists_minimalFace_subset_split_strip
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (hπ : π ≠ 0) :
    P^(π, π0) ⊂ P ↔
      ∃ F : Set (Fin n → ℝ), IsMinimalFaceOf ℝ P F ∧ F ⊆ split_strip π π0 := by
  constructor
  · intro hSplitStrict
    rw [Set.ssubset_iff_subset_ne] at hSplitStrict
    have hx_exists : ∃ x, x ∈ P ∧ x ∉ P^(π, π0) := by
      by_contra hx_exists
      have hP_subset_splitHull : P ⊆ P^(π, π0) := by
        intro x hxP
        by_contra hx_not_splitHull
        exact hx_exists ⟨x, hxP, hx_not_splitHull⟩
      exact hSplitStrict.2 (Set.Subset.antisymm hSplitStrict.1 hP_subset_splitHull)
    obtain ⟨x, hxP, hx_not_splitHull⟩ := hx_exists
    obtain ⟨E, hE_nonempty, hE_exposed, hE_strip⟩ :=
      exists_exposedFace_subset_split_strip_of_not_mem_split_hull
        P hP_polyhedron π π0 hπ hxP hx_not_splitHull
    obtain ⟨F, hF_min, hFE⟩ :=
      hP_polyhedron.exists_minimalFace_subset hE_exposed hE_nonempty
    -- Descend once from `E` to a minimal face `F`, then compose the verified subset chain.
    exact ⟨F, hF_min, Set.Subset.trans hFE hE_strip⟩
  · rintro ⟨F, hF_min, hF_strip⟩
    rw [Set.ssubset_iff_subset_ne]
    constructor
    · -- Every split hull is convexly generated from points already in `P`.
      exact split_hull_subset_of_convex P hP_polyhedron.convex π π0
    · intro hEq
      obtain ⟨x, hxF⟩ := hF_min.nonempty
      have hP_convex : Convex ℝ P := hP_polyhedron.convex
      have hDiff_convex : Convex ℝ (P \ F) := hF_min.isExtreme.convex_sdiff hP_convex
      have hBranches_subset :
          split_branch_lower P π π0 ∪ split_branch_upper P π π0 ⊆ P \ F := by
        intro y hy
        rcases hy with hyLower | hyUpper
        · rcases mem_split_branch_lower_iff.mp hyLower with ⟨hyP, hyLowerBound⟩
          refine ⟨hyP, ?_⟩
          intro hyF
          rcases mem_split_strip_iff.mp (hF_strip hyF) with ⟨hyStripLeft, _⟩
          linarith
        · rcases mem_split_branch_upper_iff.mp hyUpper with ⟨hyP, hyUpperBound⟩
          refine ⟨hyP, ?_⟩
          intro hyF
          rcases mem_split_strip_iff.mp (hF_strip hyF) with ⟨_, hyStripRight⟩
          linarith
      have hHull_subset_diff : P^(π, π0) ⊆ P \ F := by
        -- The split hull stays in `P \ F` because both generating branches do.
        rw [split_hull]
        exact convexHull_min hBranches_subset hDiff_convex
      have hx_not_splitHull : x ∉ P^(π, π0) := by
        intro hxSplitHull
        exact (hHull_subset_diff hxSplitHull).2 hxF
      have hxP : x ∈ P := (IsMinimalFaceOf.subset (𝕜 := ℝ) hF_min) hxF
      exact hx_not_splitHull (hEq.symm ▸ hxP)

/-- The pure-integer split closure of a rational polyhedron is a proper subset if and only
if the convex hull of its lattice points is a proper subset. -/
theorem split_closure_ssubset_iff_integer_hull_ssubset
    (P : Set (Fin n → ℝ))
    (hP_rational : is_rational_polyhedron P) :
    P^split ⊂ P ↔ convexHull ℝ (P ∩ ℤ^n) ⊂ P := by
  have hP_polyhedron : is_polyhedron P := by
    rcases hP_rational with ⟨m, A, b, rfl⟩
    exact ⟨m, A.map (Rat.castHom ℝ), fun i ↦ (b i : ℝ), rfl⟩
  constructor
  · intro hsplit
    rcases
        (split_closure_ssubset_iff_exists_split_hull_ssubset P hP_polyhedron.convex).mp hsplit with
      ⟨π, π0, hSplitHull⟩
    rw [Set.ssubset_iff_subset_ne]
    constructor
    · -- Every integer point lies in each split hull, so the whole integer hull does as well.
      exact (integerHull_subset_split_hull P π.1 π0).trans hSplitHull.1
    · intro hEq
      have hP_subset_splitHull : P ⊆ P^(π.1, π0) := by
        intro x hxP
        have hxIntHull : x ∈ convexHull ℝ (P ∩ ℤ^n) := hEq.symm ▸ hxP
        exact integerHull_subset_split_hull P π.1 π0 hxIntHull
      exact hSplitHull.2 hP_subset_splitHull
  · intro hIntegerHull
    have h_not_integral : ¬ is_integral P := by
      rw [is_integral_iff, ← IntegerVectors.Internal.eq_castRange]
      intro hEq
      have hP_subset_integerHull : P ⊆ convexHull ℝ (P ∩ ℤ^n) := by
        intro x hxP
        exact hEq ▸ hxP
      exact hIntegerHull.2 hP_subset_integerHull
    have hWitness :
        ∃ c : Fin n → ℤ, ∃ z : ℝ,
          IsGreatest (((Int.cast ∘ c) ⬝ᵥ ·) '' P) z ∧ ¬ ∃ k : ℤ, z = k := by
      by_contra hWitness
      have hAllInteger :
          ∀ c z,
            IsGreatest (((Int.cast ∘ c) ⬝ᵥ ·) '' P) z →
              ∃ k : ℤ, z = k := by
        intro c z hz
        by_contra hz_not_int
        exact hWitness ⟨c, z, hz, hz_not_int⟩
      exact h_not_integral
        ((rational_polyhedron_is_integral_iff_integral_linear_maxima_are_integer
          P hP_rational).2 hAllInteger)
    rcases hWitness with ⟨c, z, hGreatest, hz_not_int⟩
    rcases hGreatest.1 with ⟨xStar, hxStarP, hxStarObj⟩
    have hc_nonzero : c ≠ 0 := by
      intro hc_zero
      have hz_zero : z = (0 : ℝ) := by
        rw [← hxStarObj]
        simp [hc_zero]
      exact hz_not_int ⟨0, by simpa using hz_zero⟩
    have hfloor_lt : (Int.floor z : ℝ) < z := by
      have hfloor_le : (Int.floor z : ℝ) ≤ z := Int.floor_le z
      by_contra hnot_lt
      have hz_eq : z = (Int.floor z : ℝ) := le_antisymm (not_lt.mp hnot_lt) hfloor_le
      exact hz_not_int ⟨Int.floor z, hz_eq⟩
    have hupper_empty : split_branch_upper P c (Int.floor z) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      intro y hyUpper
      rcases mem_split_branch_upper_iff.mp hyUpper with ⟨hyP, hyUpperBound⟩
      have hy_le : Int.realDotProduct c y ≤ z := by
        simpa [Int.realDotProduct] using! hGreatest.2 ⟨y, hyP, rfl⟩
      have hz_lt_upper : z < (Int.floor z : ℝ) + 1 := Int.lt_floor_add_one z
      linarith
    have hLowerConvex : Convex ℝ (split_branch_lower P c (Int.floor z)) :=
      convex_split_branch_lower P hP_polyhedron.convex c (Int.floor z)
    have hsplitHull_eq_lower :
        P^(c, Int.floor z) = split_branch_lower P c (Int.floor z) := by
      rw [split_hull, hupper_empty, Set.union_empty, hLowerConvex.convexHull_eq]
    have hxStar_not_lower : xStar ∉ split_branch_lower P c (Int.floor z) := by
      intro hxLower
      rcases mem_split_branch_lower_iff.mp hxLower with ⟨_, hxLowerBound⟩
      have hxStarVal : Int.realDotProduct c xStar = z := by
        simpa [Int.realDotProduct] using! hxStarObj
      linarith
    have hxStar_not_splitHull : xStar ∉ P^(c, Int.floor z) := by
      rw [hsplitHull_eq_lower]
      exact hxStar_not_lower
    refine
      (split_closure_ssubset_iff_exists_split_hull_ssubset P hP_polyhedron.convex).mpr
        ⟨⟨c, hc_nonzero⟩, Int.floor z, ?_⟩
    rw [Set.ssubset_iff_subset_ne]
    constructor
    · exact split_hull_subset_of_convex P hP_polyhedron.convex c (Int.floor z)
    · intro hEq
      exact hxStar_not_splitHull (hEq.symm ▸ hxStarP)

/-- The pure-integer split closure of a rational polyhedron is a proper subset precisely
when the polyhedron is nonintegral. -/
theorem split_closure_ssubset_iff_not_is_integral
    (P : Set (Fin n → ℝ))
    (hP_rational : is_rational_polyhedron P) :
    P^split ⊂ P ↔ ¬ is_integral P := by
  rw [split_closure_ssubset_iff_integer_hull_ssubset P hP_rational, is_integral_iff,
    ← IntegerVectors.Internal.eq_castRange, Set.ssubset_iff_subset_ne]
  constructor
  · intro hss h_integral
    exact hss.2 h_integral.symm
  · intro h_not_integral
    constructor
    · have hP_polyhedron : is_polyhedron P :=
        by
          rcases hP_rational with ⟨m, A, b, rfl⟩
          exact ⟨m, A.map (Rat.castHom ℝ), fun i ↦ (b i : ℝ), rfl⟩
      have hP_convex : Convex ℝ P := hP_polyhedron.convex
      exact convexHull_min (by intro x hx; exact hx.1) hP_convex
    · exact fun h_eq ↦ h_not_integral h_eq.symm
