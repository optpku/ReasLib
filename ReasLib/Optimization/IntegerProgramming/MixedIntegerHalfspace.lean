/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.IntegerHalfspace
public import ReasLib.Optimization.MixedInteger.LatticeConvexHull

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Normed.CoordinateDual

/-!
# Convex hulls of mixed-integer halfspaces

A single weak inequality with a nonzero continuous coefficient has the
original real halfspace as the convex hull of its mixed-integer points.
If the continuous row vanishes, the hull is a cylinder over the rounded
integer halfspace obtained by normalizing the integer row by its gcd.
When both rows vanish, the sign of the bound determines whether the hull
is empty or the whole space.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

public section

open scoped BigOperators IntegerVectorNotation Matrix

variable {n p : ℕ}

namespace MixedRealPoint

/-- A point in the convex hull of the base of a cylinder lifts to its convex hull at any
fixed second coordinate. -/
lemma mem_convexHull_cylinder
    {X : Set (Fin n → ℝ)}
    {x : Fin n → ℝ}
    {y : Fin p → ℝ}
    (hx : x ∈ convexHull ℝ X) :
    (x, y) ∈ convexHull ℝ {xy : MixedRealPoint n p | xy.1 ∈ X} := by
  have hy : y ∈ convexHull ℝ (Set.univ : Set (Fin p → ℝ)) := by
    rw [convexHull_univ]
    exact Set.mem_univ y
  exact convexHull_mono (𝕜 := ℝ) (fun _ h => h.1) (mk_mem_convexHull_prod hx hy)

end MixedRealPoint

namespace MixedIntegerHalfspace

/-- The real halfspace defined by the integer row `a`, the real row `g`, and the bound `b`,
with both coordinate blocks allowed to take real values. -/
@[expose] def halfspace
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ) : Set (MixedRealPoint n p) :=
  {xy | mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy ≤ b}

/-- Membership in `halfspace a g b` is exactly the defining one-row
inequality. -/
theorem mem_halfspace_iff
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ)
    (xy : MixedRealPoint n p) :
    xy ∈ halfspace a g b ↔
      mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy ≤ b :=
  Iff.rfl

/-- The mixed-integer set
`{(x, y) ∈ ℤ^n × ℝ^p | ∑ a_j x_j + ∑ g_j y_j ≤ b}` embedded in `ℝ^n × ℝ^p`. -/
@[expose] def set
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ) : Set (MixedRealPoint n p) :=
  mixed_integer_points (halfspace a g b)

/-- Membership in `set a g b` means that the `x`-block is integral and
the defining one-row mixed inequality is satisfied. -/
theorem mem_set_iff
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ)
    (xy : MixedRealPoint n p) :
    xy ∈ set a g b ↔
      xy.1 ∈ ℤ^n ∧ mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy ≤ b := by
  rw [set, mem_mixed_integer_points_iff,
    mem_halfspace_iff, mem_mixed_integer_lattice_iff]
  simp [and_comm]

/-- The gcd-rounded pure-integer one-row hull in the first block, with the continuous block
free. If all coefficients of `a` vanish, the condition is `0 ≤ b`, giving the whole space for
`0 ≤ b` and the empty set for `b < 0`. -/
@[expose] def pureIntegerHull
    (a : Fin n → ℤ)
    (b : ℝ) : Set (MixedRealPoint n p) :=
  if ∃ j : Fin n, a j ≠ 0 then
    {xy | xy.1 ∈ PureIntegerHalfspace.roundedHalfspace a b}
  else
    {_xy | 0 ≤ b}

/-- When a coefficient of `a` is nonzero, the pure-integer hull is the cylinder over the
gcd-normalized halfspace with rounded bound, with the continuous block free. -/
theorem pureIntegerHull_eq_roundedCylinder
    (a : Fin n → ℤ)
    (b : ℝ)
    (ha : ∃ j : Fin n, a j ≠ 0) :
    pureIntegerHull a b =
      {xy : MixedRealPoint n p | xy.1 ∈ PureIntegerHalfspace.roundedHalfspace a b} := by
  simp [pureIntegerHull, ha]

/-- When every coefficient of `a` vanishes and `0 ≤ b`,
`pureIntegerHull a b` is all of `ℝ^n × ℝ^p`. -/
theorem pureIntegerHull_eq_univ_of_row_zero
    (a : Fin n → ℤ)
    (b : ℝ)
    (ha : ∀ j : Fin n, a j = 0)
    (hb : 0 ≤ b) :
    pureIntegerHull a b = (Set.univ : Set (MixedRealPoint n p)) := by
  have hzero : ¬ ∃ j : Fin n, a j ≠ 0 := by
    simp [ha]
  ext xy
  simp [pureIntegerHull, hzero, hb]

/-- When every coefficient of `a` vanishes and `b < 0`,
`pureIntegerHull a b` is empty. -/
theorem pureIntegerHull_eq_empty_of_row_zero
    (a : Fin n → ℤ)
    (b : ℝ)
    (ha : ∀ j : Fin n, a j = 0)
    (hb : b < 0) :
    pureIntegerHull a b = (∅ : Set (MixedRealPoint n p)) := by
  have hzero : ¬ ∃ j : Fin n, a j ≠ 0 := by
    simp [ha]
  have hnb : ¬ 0 ≤ b := not_le_of_gt hb
  ext xy
  simp [pureIntegerHull, hzero, hnb]

/-- The perfect formulation of a mixed-integer halfspace. A nonzero continuous coefficient
gives the original real halfspace. A zero continuous row gives the pure-integer one-row hull
with the continuous block free. If both rows vanish, the result is the whole space for
`0 ≤ b` and the empty set for `b < 0`. -/
@[expose] def formulation
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ) : Set (MixedRealPoint n p) :=
  if ∃ j : Fin p, g j ≠ 0 then
    halfspace a g b
  else
    pureIntegerHull a b

/-- If some continuous coefficient is nonzero, the perfect formulation is the original
mixed halfspace. -/
theorem formulation_eq_halfspace
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ)
    (hg : ∃ j : Fin p, g j ≠ 0) :
    formulation a g b = halfspace a g b := by
  simp [formulation, hg]

/-- If every continuous coefficient vanishes, the perfect formulation reduces to the
pure-integer one-row hull on the first block, with the second block free. -/
theorem formulation_eq_pureIntegerHull_of_continuous_zero
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ)
    (hg : ∀ j : Fin p, g j = 0) :
    formulation a g b = pureIntegerHull a b := by
  have hzero : ¬ ∃ j : Fin p, g j ≠ 0 := by
    simp [hg]
  simp [formulation, hzero]

/-- If every coefficient of `g` vanishes, the mixed-integer hull is the pure-integer
one-row hull on the first block, with the continuous block free. -/
lemma convexHull_eq_pureIntegerHull_of_continuous_zero
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ)
    (hg : ∀ j : Fin p, g j = 0) :
    convexHull ℝ (set a g b) = pureIntegerHull a b := by
  have hset :
      set a g b =
        {xy : MixedRealPoint n p | xy.1 ∈ PureIntegerHalfspace.set a b} := by
    ext xy
    rw [mem_set_iff]
    have hrow :
        mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy =
          (fun i ↦ (a i : ℝ)) ⬝ᵥ xy.1 := by
      rw [mixed_linear_objective_def]
      simp [dotProduct, hg]
    simpa [PureIntegerHalfspace.mem_set_iff, hrow]
  by_cases ha : ∃ i : Fin n, a i ≠ 0
  · have ha_nonzero : a ≠ 0 := by
      intro hzero
      rcases ha with ⟨i, hi⟩
      exact hi (by simpa [hzero] using congrFun hzero i)
    have hpureHull :
        convexHull ℝ (PureIntegerHalfspace.set a b) = PureIntegerHalfspace.roundedHalfspace a b :=
      PureIntegerHalfspace.convexHull_eq_roundedHalfspace a b ha_nonzero
    rw [pureIntegerHull_eq_roundedCylinder a b ha]
    refine Set.Subset.antisymm ?_ ?_
    · have htarget_convex :
          Convex ℝ {xy : MixedRealPoint n p | xy.1 ∈ PureIntegerHalfspace.roundedHalfspace a b} := by
        have hxconv : Convex ℝ (PureIntegerHalfspace.roundedHalfspace a b) := by
          rw [← hpureHull]
          exact convex_convexHull ℝ (PureIntegerHalfspace.set a b)
        exact hxconv.linear_preimage (LinearMap.fst ℝ (Fin n → ℝ) (Fin p → ℝ))
      refine convexHull_min ?_ htarget_convex
      intro xy hxy
      rw [hset] at hxy
      have hxHull : xy.1 ∈ convexHull ℝ (PureIntegerHalfspace.set a b) := by
        exact subset_convexHull ℝ _ hxy
      simpa [hpureHull] using hxHull
    · intro xy hxy
      have hxHull : xy.1 ∈ convexHull ℝ (PureIntegerHalfspace.set a b) := by
        simpa [hpureHull] using hxy
      have hxyHull :
          (xy.1, xy.2) ∈
            convexHull ℝ {uv : MixedRealPoint n p | uv.1 ∈ PureIntegerHalfspace.set a b} :=
        MixedRealPoint.mem_convexHull_cylinder (y := xy.2) hxHull
      simpa [hset] using hxyHull
  · have ha_zero : ∀ i : Fin n, a i = 0 := by
      simpa using ha
    by_cases hb : 0 ≤ b
    · rw [pureIntegerHull_eq_univ_of_row_zero a b ha_zero hb]
      ext xy
      constructor
      · intro hxy
        simp
      · intro hxy
        have hbox :
            xy.1 ∈ convexHull ℝ
              (Set.univ.pi
                (fun i : Fin n ↦
                  ({(((Int.floor (xy.1 i)) : ℤ) : ℝ), (((Int.ceil (xy.1 i)) : ℤ) : ℝ)} : Set ℝ))) :=
          IntegerLattice.mem_convexHull_floorCeilBox (x := xy.1)
        have hboxSubset :
            Set.univ.pi
                (fun i : Fin n ↦
                  ({(((Int.floor (xy.1 i)) : ℤ) : ℝ), (((Int.ceil (xy.1 i)) : ℤ) : ℝ)} : Set ℝ)) ⊆
              PureIntegerHalfspace.set a b := by
          intro z hz
          rw [PureIntegerHalfspace.mem_set_iff]
          refine ⟨IntegerLattice.floorCeilBox_subset_integerVectors (x := xy.1) hz, ?_⟩
          have hrow_zero : (fun i ↦ (a i : ℝ)) ⬝ᵥ z = 0 := by
            simp [dotProduct, ha_zero]
          simpa [hrow_zero] using hb
        have hxHull : xy.1 ∈ convexHull ℝ (PureIntegerHalfspace.set a b) := by
          exact (convexHull_mono hboxSubset) hbox
        have hxyHull :
            (xy.1, xy.2) ∈
              convexHull ℝ {uv : MixedRealPoint n p | uv.1 ∈ PureIntegerHalfspace.set a b} :=
          MixedRealPoint.mem_convexHull_cylinder (y := xy.2) hxHull
        simpa [hset] using hxyHull
    · have hb_lt : b < 0 := lt_of_not_ge hb
      have hsource_empty : set a g b = ∅ := by
        ext xy
        rw [hset]
        have hrow_zero : (fun i ↦ (a i : ℝ)) ⬝ᵥ xy.1 = 0 := by
          simp [dotProduct, ha_zero]
        simp [PureIntegerHalfspace.mem_set_iff, hrow_zero, not_le_of_gt hb_lt]
      rw [hsource_empty, pureIntegerHull_eq_empty_of_row_zero a b ha_zero hb_lt]
      simp

/-- If some coefficient of `g` is nonzero, the mixed-integer hull is the full halfspace.
One continuous coordinate compensates for floor/ceiling rounding on the integer block. -/
lemma convexHull_eq_halfspace_of_continuous_nonzero
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ)
    (hg : ∃ j : Fin p, g j ≠ 0) :
    convexHull ℝ (set a g b) = halfspace a g b := by
  rcases hg with ⟨j, hj⟩
  let c : Fin n → ℝ := fun i ↦ (a i : ℝ)
  let Lx : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductStrongDual c).toLinearMap
  let Ly : (Fin p → ℝ) →ₗ[ℝ] ℝ := (dotProductStrongDual g).toLinearMap
  let L : MixedRealPoint n p →ₗ[ℝ] ℝ :=
    (Lx.comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin p → ℝ))) +
      (Ly.comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin p → ℝ)))
  have hL :
      ∀ xy : MixedRealPoint n p,
        L xy = mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy := by
    intro xy
    simp [L, Lx, Ly, c, dotProductStrongDual_apply, mixed_linear_objective_def]
  have hhalfspace_convex : Convex ℝ (halfspace a g b) := by
    have hset :
        halfspace a g b = {xy : MixedRealPoint n p | L xy ≤ b} := by
      ext xy
      simp [halfspace, hL]
    rw [hset]
    exact (convex_Iic b).linear_preimage L
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ hhalfspace_convex
    intro xy hxy
    exact (mem_set_iff a g b xy).1 hxy |>.2
  · intro xy hxy
    have hxy_row :
        mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy ≤ b := by
      exact (mem_halfspace_iff a g b xy).1 hxy
    have hxBox := IntegerLattice.mem_convexHull_floorCeilBox (x := xy.1)
    rcases (mem_convexHull_iff_exists_fintype).1 hxBox with
      ⟨ι, _, w, z, hw₀, hw₁, hz, hxsum⟩
    let correction : ι → ℝ := fun i ↦ ((c ⬝ᵥ xy.1) - (c ⬝ᵥ z i)) / g j
    let lifted : ι → MixedRealPoint n p := fun i ↦ (z i, xy.2 + Pi.single j (correction i))
    have hcorrection_cancel :
        ∀ i : ι, g j * correction i = (c ⬝ᵥ xy.1) - (c ⬝ᵥ z i) := by
      intro i
      unfold correction
      field_simp [hj]
    have hlifted_mem : ∀ i : ι, lifted i ∈ set a g b := by
      intro i
      rw [mem_set_iff]
      refine ⟨IntegerLattice.floorCeilBox_subset_integerVectors (x := xy.1) (hz i), ?_⟩
      have hrow_lifted :
          mixed_linear_objective (fun i ↦ (a i : ℝ)) g (lifted i) =
            mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy := by
        calc
          mixed_linear_objective (fun i ↦ (a i : ℝ)) g (lifted i)
              = c ⬝ᵥ z i + g ⬝ᵥ (xy.2 + Pi.single j (correction i)) := by
                  simp [lifted, c, mixed_linear_objective_def]
          _ = (c ⬝ᵥ z i) + (g ⬝ᵥ xy.2 + g j * correction i) := by
                rw [dotProduct_add, dotProduct_single]
          _ = (c ⬝ᵥ xy.1) + g ⬝ᵥ xy.2 := by
                rw [hcorrection_cancel i]
                ring
          _ = mixed_linear_objective (fun i ↦ (a i : ℝ)) g xy := by
                rw [mixed_linear_objective_def]
      simpa [hrow_lifted] using hxy_row
    have hweighted_dot : ∑ i, w i * (c ⬝ᵥ z i) = c ⬝ᵥ xy.1 := by
      calc
        ∑ i, w i * (c ⬝ᵥ z i) = ∑ i, c ⬝ᵥ (w i • z i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [dotProduct_smul, smul_eq_mul]
        _ = c ⬝ᵥ ∑ i, w i • z i := (dotProduct_sum c Finset.univ (fun i ↦ w i • z i)).symm
        _ = c ⬝ᵥ xy.1 := by rw [hxsum]
    have hweighted_const :
        ∑ i, w i * (c ⬝ᵥ xy.1) = (c ⬝ᵥ xy.1) := by
      calc
        ∑ i, w i * (c ⬝ᵥ xy.1) = (∑ i, w i) * (c ⬝ᵥ xy.1) := by
              rw [Finset.sum_mul]
        _ = (c ⬝ᵥ xy.1) := by
              simp [hw₁]
    have hcorrection_sum : ∑ i, w i * correction i = 0 := by
      calc
        ∑ i, w i * correction i
            = ∑ i, (w i * ((c ⬝ᵥ xy.1) - (c ⬝ᵥ z i))) * (g j)⁻¹ := by
                unfold correction
                refine Finset.sum_congr rfl ?_
                intro i hi
                ring
        _ = (∑ i, w i * ((c ⬝ᵥ xy.1) - (c ⬝ᵥ z i))) * (g j)⁻¹ := by
              rw [Finset.sum_mul]
        _ = (∑ i, (w i * (c ⬝ᵥ xy.1) - w i * (c ⬝ᵥ z i))) * (g j)⁻¹ := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
        _ = ((∑ i, w i * (c ⬝ᵥ xy.1)) - ∑ i, w i * (c ⬝ᵥ z i)) * (g j)⁻¹ := by
              rw [Finset.sum_sub_distrib]
        _ = 0 := by
              rw [hweighted_const, hweighted_dot, sub_self, zero_mul]
    have hsum_lifted :
        ∑ i, w i • lifted i = xy := by
      refine Prod.ext ?_ ?_
      · simpa [lifted, Prod.fst_sum] using hxsum
      · funext k
        by_cases hk : k = j
        · subst k
          calc
            (∑ i, w i • lifted i).2 j = ∑ i, (w i * xy.2 j + w i * correction i) := by
                  simp [lifted, Prod.snd_sum, Pi.smul_apply]
            _ = ∑ i, w i * xy.2 j + ∑ i, w i * correction i := by
                  rw [Finset.sum_add_distrib]
            _ = (∑ i, w i) * xy.2 j + ∑ i, w i * correction i := by
                  rw [Finset.sum_mul]
            _ = xy.2 j := by
                  simp [hw₁, hcorrection_sum]
        · calc
            (∑ i, w i • lifted i).2 k = ∑ i, w i * xy.2 k := by
                  simp [lifted, Prod.snd_sum, Pi.smul_apply, hk]
            _ = (∑ i, w i) * xy.2 k := by
                  rw [Finset.sum_mul]
            _ = xy.2 k := by
                  simp [hw₁]
    exact mem_convexHull_of_exists_fintype w lifted hw₀ hw₁ hlifted_mem hsum_lifted

/-- The convex hull of the mixed-integer points satisfying one weak linear inequality is
the original halfspace if some continuous coefficient is nonzero, and otherwise the
pure-integer one-row hull with the continuous block free. -/
theorem convexHull_eq_formulation
    (a : Fin n → ℤ)
    (g : Fin p → ℝ)
    (b : ℝ) :
    convexHull ℝ (set a g b) =
      formulation a g b := by
  by_cases hg : ∃ j : Fin p, g j ≠ 0
  · -- In the mixed branch, one nonzero continuous coefficient gives the full halfspace.
    rw [formulation_eq_halfspace a g b hg]
    exact convexHull_eq_halfspace_of_continuous_nonzero a g b hg
  · have hg_zero : ∀ j : Fin p, g j = 0 := by
      simpa using hg
    -- In the pure branch, the hull is the cylinder over the pure-integer hull.
    rw [formulation_eq_pureIntegerHull_of_continuous_zero a g b hg_zero]
    exact convexHull_eq_pureIntegerHull_of_continuous_zero
      a g b hg_zero

end MixedIntegerHalfspace
