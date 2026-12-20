/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.IntegerProgramming.PeriodicRaySeparation
import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearImage

/-!
# Ambient relaxations from intersection cuts

The basis relaxation is the image of the nonnegative ray coefficient orthant
under the corner map. For a convex set containing the apex in its interior,
relaxation points outside the interior satisfy the intersection cut in ray
coordinates. The image of the cut region is a polyhedron in ambient space.

Under the lattice-free and positive ray period hypotheses, this polyhedron
contains the closed convex hull of the mixed-integer corner outside the interior.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

open scoped BigOperators Matrix
open ReasLib.Optimization.IntegerProgramming.CornerPolyhedron (mixedIntegerPrefixLattice)

namespace IntersectionCut

variable {n p k : ℕ}

/-- The unrestricted ambient image of the nonnegative ray-coordinate orthant under
`corner_point xbar rays`. -/
@[expose] def basisRelaxation
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  corner_point xbar rays '' {coeffs : Fin k → ℝ | ∀ j : Fin k, 0 ≤ coeffs j}

/-- Membership in `basisRelaxation xbar rays` means that the ambient point is represented by a
nonnegative ray coefficient vector. -/
theorem mem_basisRelaxation_iff
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (x : Fin n → ℝ) :
    x ∈ basisRelaxation xbar rays ↔
      ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          corner_point xbar rays coeffs = x := Iff.rfl

/-- Splitting a coefficient vector by whether its cut coefficient is zero recovers the original
vector on addition. The nonzero-support part carries all cut weight, and the zero-support part
contributes only an extra ray displacement to the represented point. -/
lemma splitCoeffsByCutSupport
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ) :
    let nonzeroPart : Fin k → ℝ :=
      fun j ↦ if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j
    let zeroPart : Fin k → ℝ :=
      fun j ↦ if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0
    nonzeroPart + zeroPart = coeffs ∧
      intersection_cut_coeff C xbar rays ⬝ᵥ nonzeroPart =
        intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
      intersection_cut_coeff C xbar rays ⬝ᵥ zeroPart = 0 ∧
      corner_point xbar rays coeffs =
        corner_point xbar rays nonzeroPart + ∑ j : Fin k, zeroPart j • rays j := by
  classical
  -- Split every coordinate according to whether its cut coefficient vanishes.
  dsimp
  constructor
  · funext j
    by_cases hj : intersection_cut_coeff C xbar rays j = 0
    · simp [hj]
    · simp [hj]
  constructor
  · -- The nonzero-support part retains every nonzero-cut contribution to the dot product.
    unfold dotProduct
    refine Finset.sum_congr rfl ?_
    intro j _hj
    by_cases hj0 : intersection_cut_coeff C xbar rays j = 0
    · simp [hj0]
    · simp [hj0]
  constructor
  · -- Every coordinate of the zero part is annihilated by its zero cut coefficient.
    unfold dotProduct
    refine Finset.sum_eq_zero ?_
    intro j _hj
    by_cases hj0 : intersection_cut_coeff C xbar rays j = 0
    · simp [hj0]
    · simp [hj0]
  · -- Expanding `corner_point` reduces the claim to the pointwise split of the ray sum.
    simp only [corner_point_def]
    have hsplit :
        ∑ j : Fin k, coeffs j • rays j =
          (∑ j : Fin k,
            (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
          ∑ j : Fin k,
            (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j := by
      calc
        ∑ j : Fin k, coeffs j • rays j =
            ∑ j : Fin k, (((if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) +
              (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0)) • rays j) := by
                refine Finset.sum_congr rfl ?_
                intro j _hj
                by_cases hj0 : intersection_cut_coeff C xbar rays j = 0
                · simp [hj0]
                · simp [hj0]
        _ = ∑ j : Fin k,
              ((if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j +
                (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _hj
                  rw [add_smul]
        _ =
            (∑ j : Fin k,
              (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
            ∑ j : Fin k,
              (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j := by
                rw [Finset.sum_add_distrib]
    calc
      xbar + ∑ j : Fin k, coeffs j • rays j =
          xbar +
            ((∑ j : Fin k,
                (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
              ∑ j : Fin k,
                (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j) := by
                rw [hsplit]
      _ =
          (xbar +
              ∑ j : Fin k,
                (if intersection_cut_coeff C xbar rays j = 0 then 0 else coeffs j) • rays j) +
            ∑ j : Fin k,
              (if intersection_cut_coeff C xbar rays j = 0 then coeffs j else 0) • rays j := by
                rw [add_assoc]

/-- For a convex set with an interior apex, every point of the basis relaxation outside
the interior has a nonnegative ray representation with intersection-cut value at least one. -/
lemma basisRelaxation_sdiff_interior_subset_cutDescription
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C) :
    basisRelaxation xbar rays \ interior C ⊆
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  intro x hx
  rcases hx with ⟨hx_basis, hx_not_interior⟩
  rcases (mem_basisRelaxation_iff xbar rays x).mp hx_basis with
    ⟨coeffs, hcoeffs_nonneg, rfl⟩
  -- Unpack the basis-relaxation witness and apply the outside-`interior C` cut inequality.
  refine ⟨coeffs, hcoeffs_nonneg, ?_, rfl⟩
  exact one_le_cut_of_cornerPoint_not_mem_interior
    C xbar rays hC_convex hxbar_mem hcoeffs_nonneg hx_not_interior

private lemma rayMatrix_mulVec_eq_raySum
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ) :
    (fun i j ↦ rays j i) *ᵥ coeffs = ∑ j : Fin k, coeffs j • rays j := by
  -- Compare both sides coordinatewise and expand the matrix-vector product.
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The ambient cut description is a polyhedron. Its points are represented by nonnegative
ray coefficients whose intersection-cut value is at least one. -/
lemma cutDescription_isPolyhedron
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) :
    is_polyhedron
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  let a : Fin k → ℝ := intersection_cut_coeff C xbar rays
  let H := cutRegion C xbar rays
  let R : Matrix (Fin n) (Fin k) ℝ := fun i j ↦ rays j i
  have hH_poly : is_polyhedron H := by
    -- The first row encodes the cut and the remaining rows encode nonnegativity.
    let rows : Matrix (Fin (k + 1)) (Fin k) ℝ :=
      fun i j ↦ Fin.cases (-a j) (fun i' ↦ (-(1 : Matrix (Fin k) (Fin k) ℝ)) i' j) i
    let rhs : Fin (k + 1) → ℝ := Fin.cases (-1) (fun _ ↦ 0)
    refine is_polyhedron_iff.mpr ⟨k + 1, rows, rhs, ?_⟩
    ext coeffs
    rw [mem_primal_feasible_region_iff]
    change coeffs ∈ cutRegion C xbar rays ↔ _
    rw [mem_cutRegion_iff]
    have hzero : (rows *ᵥ coeffs) 0 = -(a ⬝ᵥ coeffs) := by
      change (-a) ⬝ᵥ coeffs = _
      exact neg_dotProduct a coeffs
    have hsucc (j : Fin k) : (rows *ᵥ coeffs) j.succ = -coeffs j := by
      change ((-(1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ coeffs) j = _
      simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
    constructor
    · rintro ⟨hcoeffs_nonneg, hcut⟩ i
      cases i using Fin.cases with
      | zero =>
          rw [hzero]
          exact neg_le_neg hcut
      | succ j =>
          rw [hsucc]
          exact neg_nonpos.mpr (hcoeffs_nonneg j)
    · intro hcoeffs
      constructor
      · intro j
        have hj := hcoeffs j.succ
        rw [hsucc] at hj
        exact neg_nonpos.mp hj
      · have hcut := hcoeffs 0
        rw [hzero] at hcut
        exact le_of_neg_le_neg hcut
  have hLinear_poly := linearImage_isPolyhedron_of_polyhedron R.mulVecLin H hH_poly
  have hTranslate_poly := is_polyhedron.translate xbar hLinear_poly
  have hrewrite :
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} =
        ((fun z : Fin n → ℝ ↦ xbar + z) '' (R.mulVecLin '' H)) := by
    ext x
    constructor
    · rintro ⟨coeffs, hcoeffs_nonneg, hcut, hcorner⟩
      refine ⟨R *ᵥ coeffs, ⟨coeffs, (mem_cutRegion_iff C xbar rays coeffs).mpr
        ⟨hcoeffs_nonneg, hcut⟩, rfl⟩, ?_⟩
      calc
        xbar + R *ᵥ coeffs = corner_point xbar rays coeffs := by
          rw [corner_point_def]
          exact congrArg (fun w ↦ xbar + w) (rayMatrix_mulVec_eq_raySum rays coeffs)
        _ = x := hcorner
    · rintro ⟨z, ⟨coeffs, hcoeffs, hz⟩, rfl⟩
      rcases (mem_cutRegion_iff C xbar rays coeffs).mp hcoeffs with ⟨hcoeffs_nonneg, hcut⟩
      refine ⟨coeffs, hcoeffs_nonneg, hcut, ?_⟩
      calc
        corner_point xbar rays coeffs = xbar + R *ᵥ coeffs := by
          rw [corner_point_def]
          exact congrArg (fun w ↦ xbar + w) (rayMatrix_mulVec_eq_raySum rays coeffs).symm
        _ = xbar + z := congrArg (fun w ↦ xbar + w) hz
  rw [hrewrite]
  exact hTranslate_poly

/-- If a closed convex set has an interior apex and its interior is disjoint from the
mixed-integer prefix lattice, every ambient corner point outside the interior has a nonnegative
ray representation satisfying the intersection cut. -/
lemma ambientCorner_sdiff_interior_subset_cutDescription
    (hpn : p ≤ n)
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hC_lattice_free : Disjoint (interior C) (mixedIntegerPrefixLattice hpn)) :
    ambient_corner_polyhedron hpn xbar rays \ interior C ⊆
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  intro x hx
  rcases hx with ⟨hxP, _hx_not_mem_interior⟩
  rcases (mem_ambient_corner_polyhedron_iff hpn xbar rays x).mp hxP with
    ⟨coeffs, hcoeffs_mem, hcorner⟩
  have hcoeffs_nonneg :
      ∀ j : Fin k, 0 ≤ coeffs j :=
    (mem_corner_polyhedron_iff hpn xbar rays coeffs).mp hcoeffs_mem |>.1
  refine ⟨coeffs, hcoeffs_nonneg, ?_, hcorner⟩
  exact intersection_cut_valid_for_corner_polyhedron
    hpn C xbar rays hC_closed hC_convex hxbar_mem hC_lattice_free hcoeffs_mem

/-- For a closed convex set with an interior apex and lattice-free interior, the closed convex
hull of the mixed-integer ambient corner outside the interior lies in the ambient intersection-cut
description, under the positive lattice period hypothesis on the rays. -/
theorem closedConvexHull_ambientCorner_sdiff_interior_subset_cutDescription
    (hpn : p ≤ n)
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hperiods : HasPositiveLatticePeriods hpn rays)
    (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hC_lattice_free : Disjoint (interior C) (mixedIntegerPrefixLattice hpn)) :
    closedConvexHull ℝ (ambient_corner_polyhedron hpn xbar rays \ interior C) ⊆
      {x | ∃ coeffs : Fin k → ℝ,
        (∀ j : Fin k, 0 ≤ coeffs j) ∧
          1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs ∧
            corner_point xbar rays coeffs = x} := by
  let _ := hperiods
  have hpoly := cutDescription_isPolyhedron C xbar rays
  exact closedConvexHull_min
    (ambientCorner_sdiff_interior_subset_cutDescription
      hpn C xbar rays hC_closed hC_convex hxbar_mem hC_lattice_free)
    hpoly.convex hpoly.isClosed

end IntersectionCut

end
