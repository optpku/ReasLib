/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.Polyhedral.Function.MaxAffine

/-!
# Subgradients of polyhedral convex functions

A polyhedral convex function has a subgradient at every point where its
value is finite, including boundary points of its effective domain.
In a finite maximum of affine functions on the domain, the linear part
of any affine function attaining the maximum at the point gives a
supporting slope. For an indicator function the zero slope suffices.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

public section

namespace IsPolyhedralConvexFunction

/-- A polyhedral convex function that is finite at one point avoids bottom everywhere. -/
private theorem ne_bot_of_finite_point {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsPolyhedralConvexFunction n f) {x : Fin n → ℝ}
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) : ∀ z, f z ≠ ⊥ := by
  intro z hz
  let e := (prodLinearEquiv_append_coord n).toContinuousLinearEquiv
  have hepi : IsClosed (epigraph Set.univ f) :=
    (e.toHomeomorph.isClosed_image).1 hf.2.closed_finite_faces.1
  have hlsc := (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph f).2.2 hepi
  let r := (f x).toReal
  let μ := r - 1
  have hxepi : (x, r) ∈ epigraph Set.univ f :=
    mem_epigraph_univ_iff.mpr (EReal.coe_toReal hx.1 hx.2).ge
  have hsegment : openSegment ℝ x z ⊆ {y | f y ≤ (μ : EReal)} := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    let v := (μ - a * r) / b
    have hzepi : (z, v) ∈ epigraph Set.univ f := mem_epigraph_univ_iff.mpr (by simp [hz])
    have h := hf.1 hxepi hzepi ha.le hb.le hab
    have hheight : a * r + b * v = μ := by
      dsimp [v]
      field_simp [hb.ne']
      <;> ring
    have hle := mem_epigraph_univ_iff.mp h
    change f (a • x + b • z) ≤ ((a * r + b * v : ℝ) : EReal) at hle
    simpa only [Set.mem_setOf_eq, hheight] using hle
  have hclosure := closure_minimal hsegment (hlsc μ)
  have hbound : f x ≤ (μ : EReal) :=
    hclosure (segment_subset_closure_openSegment (left_mem_segment ℝ x z))
  rw [← EReal.coe_toReal hx.1 hx.2, EReal.coe_le_coe_iff] at hbound
  change r ≤ r - 1 at hbound
  linarith

/-- Every finite point of a polyhedral convex function has an algebraic supporting slope,
including points on the boundary of its effective domain. -/
theorem subgradientInequalitySet_nonempty {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsPolyhedralConvexFunction n f) {x : Fin n → ℝ}
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) :
    (subgradientInequalitySet f x).Nonempty := by
  classical
  obtain ⟨k, m, b, β, hkm, hre⟩ :=
    (PolyhedralConvexFunction.iff_maxAffine_add_extendedIndicator n f).1
      ⟨hf, ne_bot_of_finite_point hf hx⟩
  let C : Set (Fin n → ℝ) := {y | ∀ i : Fin m, k ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i}
  let piece (y : Fin n → ℝ) (i : Fin m) : ℝ := (∑ j, y j * b i j) - β i
  let values (y : Fin n → ℝ) : Set ℝ := {r | ∃ i : Fin m, (i : ℕ) < k ∧ r = piece y i}
  have hrepr (y : Fin n → ℝ) : f y = ((sSup (values y) : ℝ) : EReal) + extendedIndicator C y :=
    congrFun hre y
  have hxC : x ∈ C := by
    by_contra h
    exact hx.1 (by rw [hrepr, extendedIndicator_of_not_mem h, EReal.coe_add_top])
  have hvalue (y : Fin n → ℝ) (hy : y ∈ C) : f y = ((sSup (values y) : ℝ) : EReal) := by
    rw [hrepr, extendedIndicator_of_mem hy, add_zero]
  have htop (y : Fin n → ℝ) (hy : y ∉ C) : f y = ⊤ := by
    rw [hrepr, extendedIndicator_of_not_mem hy, EReal.coe_add_top]
  by_cases hk : k = 0
  · have hempty (y : Fin n → ℝ) : values y = ∅ := by
      ext r
      simp [values, hk]
    refine ⟨0, mem_subgradientInequalitySet.mpr fun y => ?_⟩
    by_cases hy : y ∈ C
    · simp [hvalue x hxC, hvalue y hy, hempty]
    · rw [htop y hy]
      exact le_top
  · let I := Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)
    have hm : 0 < m := (Nat.pos_of_ne_zero hk).trans_le hkm
    have hI : I.Nonempty := ⟨⟨0, hm⟩, by simp [I, Nat.pos_of_ne_zero hk]⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image I (piece x) hI
    have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
    have hi_mem (y : Fin n → ℝ) : piece y i ∈ values y := ⟨i, hik, rfl⟩
    have hfinite (y : Fin n → ℝ) : (values y).Finite := by
      have hset : values y = piece y '' (I : Set (Fin m)) := by
        ext r
        simp [values, I, eq_comm]
      rw [hset]
      exact I.finite_toSet.image (piece y)
    have hactive : sSup (values x) = piece x i := by
      apply le_antisymm _ (le_csSup (hfinite x).bddAbove (hi_mem x))
      apply csSup_le ⟨_, hi_mem x⟩
      rintro r ⟨j, hj, rfl⟩
      exact hmax j (by simp [I, hj])
    refine ⟨dotProductEquiv ℝ (Fin n) (b i), mem_subgradientInequalitySet.mpr fun y => ?_⟩
    by_cases hy : y ∈ C
    · rw [hvalue x hxC, hactive, hvalue y hy, dotProductEquiv_apply_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have heq : piece x i + dotProduct (b i) (y - x) = piece y i := by
        rw [dotProduct_sub, dotProduct_comm (b i) y, dotProduct_comm (b i) x]
        unfold piece dotProduct
        ring
      rw [heq]
      exact le_csSup (hfinite y).bddAbove (hi_mem y)
    · rw [htop y hy]
      exact le_top

end IsPolyhedralConvexFunction
