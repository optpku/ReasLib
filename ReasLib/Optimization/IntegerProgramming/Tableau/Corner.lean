/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearImage
public import ReasLib.Analysis.Convex.RecessionCone.Set
public import ReasLib.LinearAlgebra.FiniteCoordinate
public import ReasLib.Optimization.Constraints.ValidInequality.Normalization
public import ReasLib.Optimization.IntegerProgramming.CommonDenominator
public import ReasLib.Optimization.IntegerProgramming.Gomory
public import ReasLib.Optimization.IntegerProgramming.MixedIntegerHull
public import ReasLib.Optimization.IntegerProgramming.Tableau.Polyhedral
import all ReasLib.Optimization.IntegerProgramming.Gomory
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gomory corner polyhedra of rational tableaux

The corner is the convex hull of the rational tableau relaxation's points with
integer basic coordinates. Projecting to the nonbasic variables gives the hull
of the nonnegative ray coefficients that reconstruct those points. When the
affine span of the relaxation meets the mixed-integer lattice, the corner is
polyhedral and has affine dimension equal to the number of nonbasic variables.
Nonnegative steps along nonbasic coordinate axes preserve the projected corner,
which allows nontrivial valid lower inequalities to be normalized to a unit bound
with nonnegative coefficients.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.1.
-/

public section

open scoped BigOperators Matrix

namespace ReasLib.Tableau

open ReasLib.Optimization.IntegerProgramming

variable {I N : Type}

/-- Membership in `tableau_mixed_integer_lattice` means integrality of every coordinate in the
left summand `I`. -/
@[simp] theorem mem_mixedIntegerLattice_iff
    (x : Sum I N → ℝ) :
    x ∈ tableau_mixed_integer_lattice ↔
      ∀ i : I, ∃ z : ℤ, x (Sum.inl i) = (z : ℝ) :=
  Iff.rfl

/-- The zero tableau vector belongs to the mixed-integer lattice. -/
theorem zero_mem_mixedIntegerLattice :
    (0 : Sum I N → ℝ) ∈ tableau_mixed_integer_lattice := by
  -- Every basic coordinate of the zero vector is the integer `0`.
  intro i
  refine ⟨0, ?_⟩
  simp

/-- The tableau mixed-integer lattice is closed under addition. -/
theorem add_mem_mixedIntegerLattice
    {x y : Sum I N → ℝ}
    (hx : x ∈ tableau_mixed_integer_lattice)
    (hy : y ∈ tableau_mixed_integer_lattice) :
    x + y ∈ tableau_mixed_integer_lattice := by
  -- Add the integer basic coordinates coordinatewise.
  intro i
  rcases hx i with ⟨zx, hzx⟩
  rcases hy i with ⟨zy, hzy⟩
  refine ⟨zx + zy, ?_⟩
  simp [hzx, hzy]

/-- The tableau mixed-integer lattice is closed under integer scaling. -/
theorem intCast_smul_mem_mixedIntegerLattice
    {x : Sum I N → ℝ}
    (z : ℤ)
    (hx : x ∈ tableau_mixed_integer_lattice) :
    (z : ℝ) • x ∈ tableau_mixed_integer_lattice := by
  -- Scaling an integer basic coordinate by an integer stays integral.
  intro i
  rcases hx i with ⟨w, hw⟩
  refine ⟨z * w, ?_⟩
  simp [hw, smul_eq_mul]

/-- Finite sums of tableau mixed-integer lattice vectors stay in the
tableau mixed-integer lattice. -/
theorem sum_mem_mixedIntegerLattice
    {α : Type} (s : Finset α) (v : α → Sum I N → ℝ)
    (hv : ∀ a ∈ s, v a ∈ tableau_mixed_integer_lattice) :
    Finset.sum s v ∈ tableau_mixed_integer_lattice := by
  -- Induct over the finite sum and use additivity of the lattice condition.
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using zero_mem_mixedIntegerLattice (I := I) (N := N)
  | @insert a s ha ih =>
      have ha_mem : v a ∈ tableau_mixed_integer_lattice := hv a (by simp [ha])
      have hs_mem : Finset.sum s v ∈ tableau_mixed_integer_lattice := by
        refine ih ?_
        intro b hb
        exact hv b (by simp [hb])
      simpa [Finset.sum_insert, ha] using
        add_mem_mixedIntegerLattice (I := I) (N := N) ha_mem hs_mem

/-- A single-coordinate selector row evaluates to the chosen coordinate
times the selector scalar. -/
@[simp] private theorem sumSelectorMul_eq
    {n : ℕ}
    (i : Fin n)
    (c : ℚ)
    (x : Fin n → ℝ) :
    (∑ j : Fin n, (((if i = j then c else 0 : ℚ) : ℝ) * x j)) = (c : ℝ) * x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hij : i ≠ j := fun h => hj h.symm
    simp [hij]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

variable [Fintype N]

/-- The split `Fin`-coordinate order on tableau coordinates first lists the
basic block and then the nonbasic block. -/
@[expose] noncomputable def coordinateEquiv [Fintype I] :
    Fin (Fintype.card I + Fintype.card N) ≃ Sum I N :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Fintype.equivFin I).symm (Fintype.equivFin N).symm)

/-- The tableau coordinate equivalence with the basic and nonbasic blocks reindexed separately. -/
@[expose] noncomputable def toMixedPointEquiv [Fintype I] :
    (Sum I N → ℝ) ≃ₗ[ℝ] MixedRealPoint (Fintype.card I) (Fintype.card N) where
  toFun x :=
    (fun i ↦ x (Sum.inl ((Fintype.equivFin I).symm i)),
      fun j ↦ x (Sum.inr ((Fintype.equivFin N).symm j)))
  invFun xy :=
    Sum.elim
      (fun i ↦ xy.1 (Fintype.equivFin I i))
      (fun j ↦ xy.2 (Fintype.equivFin N j))
  left_inv := by
    intro x
    ext z
    cases z with
    | inl i => simp
    | inr j => simp
  right_inv := by
    intro xy
    ext <;> simp
  map_add' := by
    intro x y
    ext <;> simp
  map_smul' := by
    intro a x
    ext <;> simp

/-- Flattening the mixed-space tableau image gives the split `Fin`-ordered
tableau coordinates. -/
theorem appendEquiv_toMixedPointEquiv
    [Fintype I]
    (x : Sum I N → ℝ) :
    Fin.appendEquiv (Fintype.card I) (Fintype.card N) (toMixedPointEquiv x) =
      (LinearEquiv.funCongrLeft ℝ ℝ (coordinateEquiv (I := I) (N := N))) x := by
  ext t
  refine Fin.addCases ?_ ?_ t
  · intro i
    -- On the left block, both coordinate views read the same basic tableau coordinate.
    simp [toMixedPointEquiv, coordinateEquiv, LinearEquiv.funCongrLeft,
      finSumFinEquiv_symm_apply_castAdd]
  · intro j
    -- On the right block, both coordinate views read the same nonbasic tableau coordinate.
    simp [toMixedPointEquiv, coordinateEquiv, LinearEquiv.funCongrLeft,
      finSumFinEquiv_symm_apply_natAdd]

/-- The affine hull of the rational tableau relaxation contains a mixed-integer lattice point. -/
@[expose] def affineSpanHasMixedIntegerPoint
    (abar : I → N → ℚ)
    (bbar : I → ℚ) : Prop :=
  ∃ x : Sum I N → ℝ,
    x ∈ affineSpan ℝ (rationalTableauCornerRelaxation abar bbar) ∧
      x ∈ tableau_mixed_integer_lattice

/-- `affineSpanHasMixedIntegerPoint abar bbar` unfolds to the existence of a
mixed-integer lattice point in the affine hull of the rational tableau relaxation. -/
theorem affineSpanHasMixedIntegerPoint_iff
    (abar : I → N → ℚ)
    (bbar : I → ℚ) :
    affineSpanHasMixedIntegerPoint abar bbar ↔
      ∃ x : Sum I N → ℝ,
        x ∈ affineSpan ℝ (rationalTableauCornerRelaxation abar bbar) ∧
          x ∈ tableau_mixed_integer_lattice :=
  Iff.rfl

/-- The Gomory corner polyhedron `corner(B)`, namely the convex hull of the mixed-integer points
of the tableau polyhedron `P(B)`. -/
@[expose] def corner
    (abar : I → N → ℚ)
    (bbar : I → ℚ) : Set (Sum I N → ℝ) :=
  convexHull ℝ
    (rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice)

/-- `corner abar bbar` is, by definition, the convex hull of the mixed-integer
points of the rational tableau relaxation. -/
theorem corner_eq_convexHull
    (abar : I → N → ℚ)
    (bbar : I → ℚ) :
    corner abar bbar =
      convexHull ℝ (rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice) :=
  rfl

section NonbasicCoordinates

variable {n : ℕ}

/-- The projection from tableau coordinates to the nonbasic coordinate block. -/
@[expose] def nonbasicProjection : (Sum I (Fin n) → ℝ) → Fin n → ℝ :=
  LinearMap.funLeft ℝ ℝ (Sum.inr : Fin n → Sum I (Fin n))

/-- The tableau point obtained by adding to the tableau apex the ray combination with
nonbasic coefficient vector `μ`. -/
@[expose] noncomputable def nonbasicPoint
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (μ : Fin n → ℝ) : Sum I (Fin n) → ℝ :=
  basePoint (fun i ↦ (bbar i : ℝ)) +
    ∑ j : Fin n, μ j • ray (fun i k ↦ (abar i k : ℝ)) j

/-- The nonnegative coefficient vectors whose associated tableau points lie in the
mixed-integer lattice. -/
@[expose] def nonbasicGenerators
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ) : Set (Fin n → ℝ) :=
  {μ | (∀ j : Fin n, 0 ≤ μ j) ∧
    nonbasicPoint abar bbar μ ∈ tableau_mixed_integer_lattice}

/-- The corner polyhedron in nonbasic coefficient space, formed as the convex hull of the
nonnegative coefficients that reconstruct mixed-integer tableau points. -/
@[expose] def nonbasicCorner
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ) : Set (Fin n → ℝ) :=
  convexHull ℝ (nonbasicGenerators abar bbar)

/-- Membership in the nonbasic corner is membership in the convex hull of its nonnegative
mixed-integer coefficient generators. -/
theorem mem_nonbasicCorner_iff
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (μ : Fin n → ℝ) :
    μ ∈ nonbasicCorner abar bbar ↔ μ ∈ convexHull ℝ (nonbasicGenerators abar bbar) :=
  Iff.rfl

/-- Projection to the nonbasic block recovers every coefficient vector from its associated
tableau point. -/
theorem nonbasicProjection_nonbasicPoint
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (μ : Fin n → ℝ) :
    nonbasicProjection (nonbasicPoint abar bbar μ) = μ := by
  -- Evaluate the apex-plus-rays representation on each nonbasic coordinate.
  funext j
  simp only [nonbasicProjection, LinearMap.funLeft_apply, nonbasicPoint, Pi.add_apply,
    basePoint, Sum.elim_inr, zero_add, sum_smul_ray_apply_inr]

/-- Changing the nonbasic coefficient at `j` by `a` translates the reconstructed point by
`a` times the corresponding tableau ray. -/
private theorem nonbasicPoint_add_single
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (μ : Fin n → ℝ)
    (j : Fin n)
    (a : ℝ) :
    nonbasicPoint abar bbar (μ + a • Pi.single j (1 : ℝ)) =
      nonbasicPoint abar bbar μ + a • ray (fun i k ↦ (abar i k : ℝ)) j := by
  classical
  unfold nonbasicPoint
  simp only [Pi.add_apply, add_smul]
  rw [Finset.sum_add_distrib]
  have hsingle :
      (∑ k : Fin n, (a • (Pi.single j (1 : ℝ) : Fin n → ℝ)) k •
        ray (fun i l ↦ (abar i l : ℝ)) k) =
        a • ray (fun i k ↦ (abar i k : ℝ)) j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · simp
  rw [hsingle, add_assoc]

/-- Rebuilding a point of the rational tableau relaxation from its nonbasic coordinates
recovers the original point. -/
theorem nonbasicPoint_projection_of_mem_relaxation
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (x : Sum I (Fin n) → ℝ)
    (hx : x ∈ rationalTableauCornerRelaxation abar bbar) :
    nonbasicPoint abar bbar (nonbasicProjection x) = x := by
  -- Put the feasible point in its unique apex-plus-rays normal form.
  rcases
      (mem_relaxation_iff_exists_nonneg_rayCombination
        (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) x).1 hx with
    ⟨μ, _, hxμ⟩
  have hxμPoint : x = nonbasicPoint abar bbar μ := hxμ
  rw [hxμPoint, nonbasicProjection_nonbasicPoint]

/-- Projecting the mixed-integer points of the rational tableau relaxation gives exactly
the nonbasic coefficient generators. -/
theorem nonbasicProjection_image_generators
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ) :
    nonbasicProjection ''
        (rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice) =
      nonbasicGenerators abar bbar := by
  -- Match image witnesses in both directions using the projection and reconstruction laws.
  ext μ
  constructor
  · rintro ⟨x, ⟨hxP, hxZ⟩, rfl⟩
    constructor
    · exact ((mem_rationalTableauCornerRelaxation_iff abar bbar x).1 hxP).2
    · rw [nonbasicPoint_projection_of_mem_relaxation abar bbar x hxP]
      exact hxZ
  · rintro ⟨hμ, hμZ⟩
    refine ⟨nonbasicPoint abar bbar μ, ?_, ?_⟩
    · constructor
      · exact (mem_relaxation_iff_exists_nonneg_rayCombination
          (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) _).2 ⟨μ, hμ, rfl⟩
      · exact hμZ
    · exact nonbasicProjection_nonbasicPoint abar bbar μ

/-- The nonbasic coefficient-space corner is the projection of the ambient corner
polyhedron onto the nonbasic coordinate block. -/
theorem nonbasicCorner_eq_projection_image
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ) :
    nonbasicCorner abar bbar = nonbasicProjection '' corner abar bbar := by
  -- Identify the projected generators and commute the linear projection with the convex hull.
  rw [nonbasicCorner, corner_eq_convexHull, ← nonbasicProjection_image_generators]
  exact (LinearMap.image_convexHull
    (LinearMap.funLeft ℝ ℝ (Sum.inr : Fin n → Sum I (Fin n)))
    (rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice)).symm

end NonbasicCoordinates

section ColumnDenominators

variable [Fintype I]

/-- The `j`-th rational tableau column, reindexed in the order given by `Fintype.equivFin`. -/
@[expose] noncomputable def column
    (abar : I → N → ℚ)
    (j : N) : Fin (Fintype.card I) → ℚ :=
  fun k ↦ abar ((Fintype.equivFin I).symm k) j

/-- The common denominator of the `j`-th tableau column. -/
@[expose] noncomputable def columnDenominator
    (abar : I → N → ℚ)
    (j : N) : ℕ :=
  rational_vector_common_denominator (column abar j)

omit [Fintype N] in
/-- Every tableau column denominator is nonzero because all rational
denominators are positive. -/
theorem columnDenominator_ne_zero
    (abar : I → N → ℚ)
    (j : N) :
    columnDenominator abar j ≠ 0 :=
  rational_vector_common_denominator_ne_zero (column abar j)

omit [Fintype N] in
/-- The denominator-clearing integer vector records the real values
`D_j * ā_{ij}` on the basic block. -/
private theorem column_scaled_entry_eq_real
    (abar : I → N → ℚ)
    (j : N)
    (i : I) :
    (((common_denominator_scaled_vector (column abar j) ((Fintype.equivFin I) i) : ℤ) : ℝ)) =
      (columnDenominator abar j : ℝ) * (abar i j : ℝ) := by
  -- Evaluate the real scaling equation at the reindexed basic coordinate.
  simpa [column, columnDenominator, Pi.smul_apply, smul_eq_mul] using
    congrFun (common_denominator_scaled_vector_eq_smul_real (column abar j))
      (Fintype.equivFin I i)

omit [Fintype N] in
/-- Clearing the denominators in one tableau column makes the scaled tableau
ray mixed-integer on the basic block. -/
theorem columnDenominator_smul_ray_mem_mixedIntegerLattice
    (abar : I → N → ℚ)
    (j : N) :
    ((columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j) ∈
      tableau_mixed_integer_lattice := by
  -- On each basic coordinate, the scaled ray becomes the negative of an explicit integer.
  apply (mem_mixedIntegerLattice_iff _).2
  intro i
  refine ⟨-common_denominator_scaled_vector (column abar j) ((Fintype.equivFin I) i), ?_⟩
  calc
    (((columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j) (Sum.inl i))
        = (columnDenominator abar j : ℝ) * (-(abar i j : ℝ)) := by
            simp [Pi.smul_apply, smul_eq_mul]
    _ = -((columnDenominator abar j : ℝ) * (abar i j : ℝ)) := by ring
    _ = -(((common_denominator_scaled_vector (column abar j) ((Fintype.equivFin I) i) :
          ℤ) : ℝ)) := by
            rw [column_scaled_entry_eq_real]
    _ = ((-common_denominator_scaled_vector (column abar j) ((Fintype.equivFin I) i) : ℤ) :
          ℝ) := by
            simp

/-- Reducing coefficients by integer multiples of cleared rays separates the
original ray combination from its lattice correction term. -/
private theorem reducedRayCombination_eq_add_clearedRayCombination
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (r : N → E)
    (μ : N → ℝ)
    (D : N → ℝ)
    (q : N → ℤ) :
    (∑ j : N, (μ j - (q j : ℝ) * D j) • r j) =
      ∑ j : N, μ j • r j + ∑ j : N, (-(q j : ℝ)) • (D j • r j) := by
  -- Normalize each coefficient once so the lattice correction is a separate finite sum.
  calc
    ∑ j : N, (μ j - (q j : ℝ) * D j) • r j
        = ∑ j : N, (μ j • r j + (-(q j : ℝ)) • (D j • r j)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            calc
              (μ j - (q j : ℝ) * D j) • r j
                  = (μ j + (-(q j : ℝ)) * D j) • r j := by
                      congr 1
                      ring
              _ = μ j • r j + ((-(q j : ℝ)) * D j) • r j := by
                    rw [add_smul]
              _ = μ j • r j + (-(q j : ℝ)) • (D j • r j) := by
                    rw [← smul_smul]
    _ = ∑ j : N, μ j • r j + ∑ j : N, (-(q j : ℝ)) • (D j • r j) := by
          rw [Finset.sum_add_distrib]

omit [Fintype I] in
/-- An affine-hull mixed-integer witness can be reduced modulo the tableau
column denominators to produce a feasible mixed-integer point of `P(B)`. -/
theorem exists_mixedIntegerPoint_mem_relaxation
    [Finite I]
    (abar : I → N → ℚ)
    (bbar : I → ℚ)
    (h_affine : affineSpanHasMixedIntegerPoint abar bbar) :
    ∃ x : Sum I N → ℝ,
      x ∈ rationalTableauCornerRelaxation abar bbar ∧
        x ∈ tableau_mixed_integer_lattice := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  rcases h_affine with ⟨x, hx_aff, hx_lattice⟩
  have hx_hull : x ∈ affineHull (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) := by
    -- Rewrite the affine-span assumption to the explicit tableau affine hull.
    have hx_real :
        x ∈ affineSpan ℝ (relaxation (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ))) :=
      hx_aff
    rwa [affineSpan_relaxation_eq_affineHull] at hx_real
  rcases (mem_affineHull_iff_exists_rayCombination
    (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) x).1 hx_hull with ⟨μ, rfl⟩
  let q : N → ℤ := fun j ↦ ⌊μ j / (columnDenominator abar j : ℝ)⌋
  let μred : N → ℝ :=
    fun j ↦ μ j - (q j : ℝ) * (columnDenominator abar j : ℝ)
  refine ⟨tableauCornerBasePoint bbar + ∑ j : N, μred j • ray (fun i j ↦ (abar i j : ℝ)) j, ?_, ?_⟩
  · -- The reduced coefficients stay nonnegative, so they define a feasible tableau point.
    refine
      (mem_relaxation_iff_exists_nonneg_rayCombination
        (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) _).2 ?_
    refine ⟨μred, ?_, rfl⟩
    intro j
    have hDnat : 0 < columnDenominator abar j :=
      Nat.pos_of_ne_zero (columnDenominator_ne_zero abar j)
    have hDreal : 0 < (columnDenominator abar j : ℝ) := by
      exact_mod_cast hDnat
    simpa [μred, q] using Int.sub_floor_div_mul_nonneg (μ j) hDreal
  · -- The reduced point is the original lattice point plus an integer combination of cleared rays.
    have hcorrection :
        (∑ j : N, (-(q j : ℝ)) •
            (((columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j))) ∈
          tableau_mixed_integer_lattice := by
      refine sum_mem_mixedIntegerLattice
        (s := Finset.univ)
        (v := fun j : N ↦ (-(q j : ℝ)) •
          (((columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j))) ?_
      intro j hj
      simpa using
        intCast_smul_mem_mixedIntegerLattice
          (I := I) (N := N) (-q j)
          (columnDenominator_smul_ray_mem_mixedIntegerLattice
            (I := I) (N := N) abar j)
    have hrewrite :
        tableauCornerBasePoint bbar + ∑ j : N, μred j • ray (fun i j ↦ (abar i j : ℝ)) j =
          (tableauCornerBasePoint bbar + ∑ j : N, μ j • ray (fun i j ↦ (abar i j : ℝ)) j) +
            ∑ j : N, (-(q j : ℝ)) •
              (((columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j)) := by
      have hsum :=
        congrArg
          (fun y : Sum I N → ℝ ↦ tableauCornerBasePoint bbar + y)
          (reducedRayCombination_eq_add_clearedRayCombination
            (r := ray (fun i j ↦ (abar i j : ℝ)))
            (μ := μ)
            (D := fun j ↦ (columnDenominator abar j : ℝ))
            (q := q))
      simpa [μred, q, add_assoc, add_left_comm, add_comm] using hsum
    rw [hrewrite]
    exact add_mem_mixedIntegerLattice (I := I) (N := N) hx_lattice hcorrection

end ColumnDenominators

section NonbasicRecession

variable {n : ℕ}

/-- Translating a nonbasic generator in coordinate `j` by a natural multiple of the
column denominator preserves nonnegativity and integrality of the reconstructed basic
coordinates. -/
private theorem nonbasicGenerators_add_denominator_multiple
    [Fintype I]
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (μ : Fin n → ℝ)
    (hμ : μ ∈ nonbasicGenerators abar bbar)
    (j : Fin n)
    (k : ℕ) :
    μ + ((k : ℝ) * (columnDenominator abar j : ℝ)) • Pi.single j (1 : ℝ) ∈
      nonbasicGenerators abar bbar := by
  classical
  rcases hμ with ⟨hμ_nonneg, hμ_lattice⟩
  constructor
  · intro i
    by_cases hij : i = j
    · subst i
      simpa using
        add_nonneg (hμ_nonneg j)
          (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg (columnDenominator abar j)))
    · simpa [hij] using hμ_nonneg i
  · rw [nonbasicPoint_add_single]
    refine add_mem_mixedIntegerLattice hμ_lattice ?_
    simpa only [Int.cast_natCast, smul_smul] using
      intCast_smul_mem_mixedIntegerLattice (k : ℤ)
        (columnDenominator_smul_ray_mem_mixedIntegerLattice abar j)

/-- Each nonbasic coordinate vector is a recession direction of the rational tableau corner,
with the column denominator supplying a positive step that preserves its generators. -/
private theorem single_mem_nonbasicCorner_recessionCone
    [enumeration : Fintype I]
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (j : Fin n) :
    Pi.single j (1 : ℝ) ∈ Set.rayRecessionCone ℝ (nonbasicCorner abar bbar) := by
  let S := nonbasicGenerators abar bbar
  let e : Fin n → ℝ := Pi.single j (1 : ℝ)
  let D : ℝ := columnDenominator abar j
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast Nat.pos_of_ne_zero (columnDenominator_ne_zero abar j)
  have htranslated : S ⊆ (fun y : Fin n → ℝ ↦ y + D • e) ⁻¹' convexHull ℝ S := by
    intro μ hμ
    change μ + D • e ∈ convexHull ℝ S
    exact subset_convexHull ℝ S (by
      simpa only [D, e, Nat.cast_one, one_mul] using
        nonbasicGenerators_add_denominator_multiple abar bbar μ hμ j 1)
  exact mem_recessionCone_of_add_mem_fixed_t (convex_convexHull ℝ S) hD
    (convexHull_min htranslated ((convex_convexHull ℝ S).translate_preimage_left (D • e)))

/-- The nonbasic corner of a rational tableau is closed under translation by any nonnegative
step along a nonbasic coordinate. -/
theorem nonbasicCorner_add_nonneg_single
    {I : Type} [Finite I] {n : ℕ}
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    {x : Fin n → ℝ}
    (hx : x ∈ nonbasicCorner abar bbar)
    (j : Fin n)
    (a : ℝ)
    (ha : 0 ≤ a) :
    x + a • Pi.single j (1 : ℝ) ∈ nonbasicCorner abar bbar :=
  Set.mem_rayRecessionCone_iff.mp
    (single_mem_nonbasicCorner_recessionCone (enumeration := Fintype.ofFinite I) abar bbar j)
    hx a ha

/-- For a nonempty rational tableau corner in nonbasic coordinates, a valid lower inequality
`δ ≤ γ ⬝ᵥ x` that fails on the nonnegative orthant has nonnegative normalized coefficients
`δ⁻¹ • γ` and a valid unit lower bound on the corner. -/
theorem nonbasicCorner_normalize_inequality
    {I : Type} [Finite I] {n : ℕ}
    (abar : I → Fin n → ℚ)
    (bbar : I → ℚ)
    (hcorner_nonempty : (nonbasicCorner abar bbar).Nonempty)
    (γ : Fin n → ℝ)
    (δ : ℝ)
    (hineq : IsNontrivialValidGeInequality (nonbasicCorner abar bbar) γ δ) :
    (∀ j : Fin n, 0 ≤ (δ⁻¹ • γ) j) ∧
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ nonbasicCorner abar bbar → 1 ≤ (δ⁻¹ • γ) ⬝ᵥ x := by
  have hsubset : nonbasicCorner abar bbar ⊆ Set.univ.pi (fun _ ↦ Set.Ici (0 : ℝ)) := by
    apply convexHull_min _ (convex_pi (fun _ _ ↦ convex_Ici (0 : ℝ)))
    intro μ hμ
    exact Set.mem_univ_pi.mpr hμ.1
  have hnonneg : ∀ ⦃x⦄, x ∈ nonbasicCorner abar bbar → ∀ j : Fin n, 0 ≤ x j :=
    fun _ hx ↦ Set.mem_univ_pi.mp (hsubset hx)
  have hray :
      ∀ j : Fin n, ∀ ⦃x⦄, x ∈ nonbasicCorner abar bbar → ∀ a : ℝ, 0 ≤ a →
        x + a • Pi.single j (1 : ℝ) ∈ nonbasicCorner abar bbar :=
    fun j _ hx a ha ↦ nonbasicCorner_add_nonneg_single abar bbar hx j a ha
  exact ⟨IsNontrivialValidGeInequality.normalized_coeff_nonneg_of_coordinateRays
      (nonbasicCorner abar bbar) hnonneg hray hcorner_nonempty γ δ hineq,
    IsNontrivialValidGeInequality.normalized_valid_of_coordinateRays
      (nonbasicCorner abar bbar) hnonneg hray hcorner_nonempty γ δ hineq⟩

end NonbasicRecession

/-- Once one feasible mixed-integer tableau point is known, every tableau
ray lies in the affine direction of the corner hull. -/
theorem ray_mem_direction_affineSpan_corner
    [Finite I]
    (abar : I → N → ℚ)
    (bbar : I → ℚ)
    {x0 : Sum I N → ℝ}
    (hx0_relax : x0 ∈ rationalTableauCornerRelaxation abar bbar)
    (hx0_lattice : x0 ∈ tableau_mixed_integer_lattice)
    (j : N) :
    ray (fun i j ↦ (abar i j : ℝ)) j ∈
      (affineSpan ℝ (corner abar bbar)).direction := by
  let _ : Fintype I := Fintype.ofFinite I
  -- Place the cleared ray between two generators of the corner hull, then divide by the
  -- nonzero denominator.
  have hx0_corner : x0 ∈ corner abar bbar := by
    rw [corner_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨hx0_relax, hx0_lattice⟩
  have hD_nonneg :
      0 ≤ (columnDenominator abar j : ℝ) := by
    exact Nat.cast_nonneg _
  have hshift_relax :
      x0 + (columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j ∈
        rationalTableauCornerRelaxation abar bbar := by
    exact (mem_recessionCone_iff.mp
      (ray_mem_recessionCone_relaxation (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) j))
      hx0_relax _ hD_nonneg
  have hshift_lattice :
      x0 + (columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j ∈
        tableau_mixed_integer_lattice := by
    exact add_mem_mixedIntegerLattice (I := I) (N := N)
      hx0_lattice
      (columnDenominator_smul_ray_mem_mixedIntegerLattice
        (I := I) (N := N) abar j)
  have hshift_corner :
      x0 + (columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j ∈
        corner abar bbar := by
    rw [corner_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨hshift_relax, hshift_lattice⟩
  have hx0_aff :
      x0 ∈ affineSpan ℝ (corner abar bbar) :=
    subset_affineSpan ℝ _ hx0_corner
  have hshift_aff :
      x0 + (columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j ∈
        affineSpan ℝ (corner abar bbar) :=
    subset_affineSpan ℝ _ hshift_corner
  have hscaled :
      (columnDenominator abar j : ℝ) • ray (fun i j ↦ (abar i j : ℝ)) j ∈
        (affineSpan ℝ (corner abar bbar)).direction := by
    have hdiff := AffineSubspace.vsub_mem_direction hshift_aff hx0_aff
    simpa [vsub_eq_sub, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hdiff
  have hD_ne_zero : (columnDenominator abar j : ℝ) ≠ 0 := by
    exact_mod_cast columnDenominator_ne_zero (I := I) (N := N) abar j
  -- Scale away the nonzero denominator to recover the original tableau ray.
  simpa [smul_smul, hD_ne_zero] using
    (Submodule.smul_mem
      ((affineSpan ℝ (corner abar bbar)).direction)
      ((columnDenominator abar j : ℝ)⁻¹)
      hscaled)

/-- The transported tableau relaxation is an explicit rational mixed
polyhedron in separate basic and nonbasic coordinates. -/
theorem exists_rationalMixedPolyhedron_eq_image_relaxation
    [Fintype I]
    (abar : I → N → ℚ)
    (bbar : I → ℚ) :
    ∃ m : ℕ,
      ∃ A : Matrix (Fin m) (Fin (Fintype.card I)) ℚ,
          ∃ G : Matrix (Fin m) (Fin (Fintype.card N)) ℚ,
          ∃ b : Fin m → ℚ,
            toMixedPointEquiv '' rationalTableauCornerRelaxation abar bbar =
              rational_mixed_polyhedron A G b := by
  let m := Fintype.card I + (Fintype.card I + Fintype.card N)
  let A : Matrix (Fin m) (Fin (Fintype.card I)) ℚ :=
    Matrix.of fun r c =>
      match finSumFinEquiv.symm r with
      | Sum.inl i => if i = c then 1 else 0
      | Sum.inr s =>
          match finSumFinEquiv.symm s with
          | Sum.inl i => if i = c then -1 else 0
          | Sum.inr _ => 0
  let G : Matrix (Fin m) (Fin (Fintype.card N)) ℚ :=
    Matrix.of fun r c =>
      match finSumFinEquiv.symm r with
      | Sum.inl i => abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm c)
      | Sum.inr s =>
          match finSumFinEquiv.symm s with
          | Sum.inl i => -abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm c)
          | Sum.inr j => if j = c then -1 else 0
  let b : Fin m → ℚ :=
    fun r =>
      match finSumFinEquiv.symm r with
      | Sum.inl i => bbar ((Fintype.equivFin I).symm i)
      | Sum.inr s =>
          match finSumFinEquiv.symm s with
          | Sum.inl i => -bbar ((Fintype.equivFin I).symm i)
          | Sum.inr _ => 0
  refine ⟨m, A, G, b, ?_⟩
  ext xy
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_rationalTableauCornerRelaxation_iff] at hx
    rw [mem_rational_mixed_polyhedron_iff]
    intro r
    rcases hrow : finSumFinEquiv.symm r with i | s
    · have hi := hx.1 ((Fintype.equivFin I).symm i)
      have hsum :
          ∑ j : Fin (Fintype.card N),
              ↑(abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm j)) *
                x (Sum.inr ((Fintype.equivFin N).symm j)) =
            ∑ j : N, (abar ((Fintype.equivFin I).symm i) j : ℝ) * x (Sum.inr j) := by
        simpa using
          (Equiv.sum_comp (Fintype.equivFin N)
            (fun j : Fin (Fintype.card N) ↦
              (abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm j) : ℝ) *
                x (Sum.inr ((Fintype.equivFin N).symm j)))).symm
      have hiLe :
          x (Sum.inl ((Fintype.equivFin I).symm i)) +
              ∑ j : Fin (Fintype.card N),
                ↑(abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm j)) *
                  x (Sum.inr ((Fintype.equivFin N).symm j)) ≤
            (bbar ((Fintype.equivFin I).symm i) : ℝ) := by
        rw [hsum]
        linarith
      simpa [A, G, b, hrow, Matrix.mulVec, dotProduct, toMixedPointEquiv,
        sumSelectorMul_eq] using hiLe
    · rcases hs : finSumFinEquiv.symm s with i | j
      · have hi := hx.1 ((Fintype.equivFin I).symm i)
        have hsum :
            ∑ j' : Fin (Fintype.card N),
                ↑(abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm j')) *
                  x (Sum.inr ((Fintype.equivFin N).symm j')) =
              ∑ j' : N, (abar ((Fintype.equivFin I).symm i) j' : ℝ) * x (Sum.inr j') := by
          simpa using
            (Equiv.sum_comp (Fintype.equivFin N)
              (fun j' : Fin (Fintype.card N) ↦
                (abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm j') : ℝ) *
                  x (Sum.inr ((Fintype.equivFin N).symm j')))).symm
        have hiEq :
            x (Sum.inl ((Fintype.equivFin I).symm i)) +
                ∑ j' : Fin (Fintype.card N),
                  ↑(abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm j')) *
                    x (Sum.inr ((Fintype.equivFin N).symm j')) =
              (bbar ((Fintype.equivFin I).symm i) : ℝ) := by
          rw [hsum]
          linarith
        have hiLe :
            (bbar ((Fintype.equivFin I).symm i) : ℝ) +
                (-1 : ℝ) * x (Sum.inl ((Fintype.equivFin I).symm i)) ≤
              ∑ j' : Fin (Fintype.card N),
                ↑(abar ((Fintype.equivFin I).symm i) ((Fintype.equivFin N).symm j')) *
                  x (Sum.inr ((Fintype.equivFin N).symm j')) := by
          linarith
        simpa [A, G, b, hrow, hs, Matrix.mulVec, dotProduct, toMixedPointEquiv,
          Rat.cast_neg,
          sumSelectorMul_eq] using hiLe
      · have hjLe : -x (Sum.inr ((Fintype.equivFin N).symm j)) ≤ (0 : ℝ) := by
          simpa using neg_nonpos.mpr (hx.2 ((Fintype.equivFin N).symm j))
        simpa [A, G, b, hrow, hs, Matrix.mulVec, dotProduct, toMixedPointEquiv,
          Rat.cast_neg,
          sumSelectorMul_eq] using hjLe
  · intro hxy
    have hxy_eq :
        toMixedPointEquiv ((toMixedPointEquiv (I := I) (N := N)).symm xy) = xy :=
      (toMixedPointEquiv (I := I) (N := N)).apply_symm_apply xy
    refine ⟨(toMixedPointEquiv (I := I) (N := N)).symm xy, ?_, hxy_eq⟩
    rw [mem_rational_mixed_polyhedron_iff] at hxy
    rw [mem_rationalTableauCornerRelaxation_iff]
    constructor
    · intro i
      let iFin : Fin (Fintype.card I) := Fintype.equivFin I i
      have hi₁ :
          xy.1 iFin +
              ∑ j : Fin (Fintype.card N), ↑(abar i ((Fintype.equivFin N).symm j)) * xy.2 j ≤
            (bbar i : ℝ) := by
        simpa [A, G, b, Matrix.mulVec, dotProduct, iFin, sumSelectorMul_eq] using
          hxy (Fin.castAdd (Fintype.card I + Fintype.card N) iFin)
      have hi₂ :
          (bbar i : ℝ) ≤
            ∑ j : Fin (Fintype.card N), ↑(abar i ((Fintype.equivFin N).symm j)) * xy.2 j +
              xy.1 iFin := by
        have hi₂' :
            (bbar i : ℝ) + (-1 : ℝ) * xy.1 iFin ≤
              ∑ j : Fin (Fintype.card N), ↑(abar i ((Fintype.equivFin N).symm j)) * xy.2 j := by
          simpa [A, G, b, Matrix.mulVec, dotProduct, iFin, Rat.cast_neg,
            sumSelectorMul_eq,
            finSumFinEquiv_symm_apply_natAdd, Fin.castAdd_natAdd] using
            hxy (Fin.natAdd (Fintype.card I) (Fin.castAdd (Fintype.card N) iFin))
        linarith
      have heq :
          xy.1 iFin +
              ∑ j : Fin (Fintype.card N), ↑(abar i ((Fintype.equivFin N).symm j)) * xy.2 j =
            (bbar i : ℝ) := by
        linarith
      have hsum :
          ∑ j : Fin (Fintype.card N), ↑(abar i ((Fintype.equivFin N).symm j)) * xy.2 j =
            ∑ j : N, (abar i j : ℝ) *
              ((toMixedPointEquiv (I := I) (N := N)).symm xy) (Sum.inr j) := by
        simpa [toMixedPointEquiv] using
          (Equiv.sum_comp (Fintype.equivFin N)
            (fun j : Fin (Fintype.card N) ↦
              (abar i ((Fintype.equivFin N).symm j) : ℝ) * xy.2 j)).symm
      have hcoord :
          xy.1 iFin =
            (bbar i : ℝ) -
              ∑ j : Fin (Fintype.card N), ↑(abar i ((Fintype.equivFin N).symm j)) * xy.2 j := by
        linarith [heq]
      change ((toMixedPointEquiv (I := I) (N := N)).symm xy) (Sum.inl i) =
        (bbar i : ℝ) -
          ∑ j : N, (abar i j : ℝ) *
            ((toMixedPointEquiv (I := I) (N := N)).symm xy) (Sum.inr j)
      simpa [toMixedPointEquiv, hsum] using hcoord
    · intro j
      let jFin : Fin (Fintype.card N) := Fintype.equivFin N j
      have hjLe : (-1 : ℝ) * xy.2 jFin ≤ (0 : ℝ) := by
        simpa [A, G, b, Matrix.mulVec, dotProduct, jFin, Rat.cast_neg,
          sumSelectorMul_eq,
          finSumFinEquiv_symm_apply_natAdd, Fin.castAdd_natAdd] using
          hxy (Fin.natAdd (Fintype.card I) (Fin.natAdd (Fintype.card I) jFin))
      have hjNeg : -xy.2 jFin ≤ (0 : ℝ) := by
        simpa using hjLe
      change 0 ≤ ((toMixedPointEquiv (I := I) (N := N)).symm xy) (Sum.inr j)
      simpa [toMixedPointEquiv] using neg_nonpos.mp hjNeg

/-- Reindexing the basic and nonbasic tableau blocks separately maps the tableau
mixed-integer lattice onto the mixed lattice in split finite coordinates. -/
theorem toMixedPoint_image_mixedIntegerLattice
    [Fintype I] :
    toMixedPointEquiv '' tableau_mixed_integer_lattice =
      mixed_integer_lattice (Fintype.card I) (Fintype.card N) := by
  ext xy
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_mixed_integer_lattice_exists_iff]
    classical
    refine ⟨fun i ↦ Classical.choose (hx ((Fintype.equivFin I).symm i)), ?_⟩
    ext i
    exact Classical.choose_spec (hx ((Fintype.equivFin I).symm i))
  · intro hxy
    rw [mem_mixed_integer_lattice_exists_iff] at hxy
    have hxy_eq :
        toMixedPointEquiv (toMixedPointEquiv.symm xy) = xy :=
      (toMixedPointEquiv (I := I) (N := N)).apply_symm_apply xy
    refine ⟨toMixedPointEquiv.symm xy, ?_, hxy_eq⟩
    rcases hxy with ⟨z, hz⟩
    intro i
    refine ⟨z (Fintype.equivFin I i), ?_⟩
    simpa [toMixedPointEquiv] using congrFun hz (Fintype.equivFin I i)

/-- Transporting the corner hull aligns it with the mixed-integer hull of
the transported tableau relaxation. -/
theorem toMixedPoint_image_corner
    [Fintype I]
    (abar : I → N → ℚ)
    (bbar : I → ℚ) :
    toMixedPointEquiv '' corner abar bbar =
      convexHull ℝ
        (mixed_integer_points
          (toMixedPointEquiv '' rationalTableauCornerRelaxation abar bbar)) := by
  rw [corner_eq_convexHull]
  calc
    toMixedPointEquiv ''
        convexHull ℝ (rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice)
        =
          convexHull ℝ
            (toMixedPointEquiv ''
              (rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice)) := by
            simpa using
              (toMixedPointEquiv (I := I) (N := N)).toLinearMap.image_convexHull
                (rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice)
    _ = convexHull ℝ
          ((toMixedPointEquiv '' rationalTableauCornerRelaxation abar bbar) ∩
            mixed_integer_lattice (Fintype.card I) (Fintype.card N)) := by
          congr 1
          ext xy
          constructor
          · rintro ⟨x, ⟨hxP, hxL⟩, rfl⟩
            constructor
            · exact ⟨x, hxP, rfl⟩
            · have hxy :
                toMixedPointEquiv x ∈
                  toMixedPointEquiv '' tableau_mixed_integer_lattice :=
                  ⟨x, hxL, rfl⟩
              simpa [toMixedPoint_image_mixedIntegerLattice
                (I := I) (N := N)] using hxy
          · rintro ⟨hxyP, hxyL⟩
            rcases hxyP with ⟨x, hxP, rfl⟩
            have himage :
                toMixedPointEquiv x ∈
                  toMixedPointEquiv '' tableau_mixed_integer_lattice := by
              simpa [toMixedPoint_image_mixedIntegerLattice
                (I := I) (N := N)] using hxyL
            rcases himage with ⟨x', hxL, hx'eq⟩
            have hxx' : x' = x := (toMixedPointEquiv (I := I) (N := N)).injective <| by
              simpa using hx'eq
            subst hxx'
            exact ⟨x', ⟨hxP, hxL⟩, rfl⟩
    _ = convexHull ℝ
          (mixed_integer_points
            (toMixedPointEquiv '' rationalTableauCornerRelaxation abar bbar)) := by
          rfl

section Polyhedrality

variable [Fintype I]

/-- If the affine hull of `P(B)` contains a point of the tableau-coordinate
mixed-integer lattice `ℤ^p × ℝ^(n - p)`, then the canonical `Fin`-coordinate view of `corner(B)`
is a polyhedron. -/
theorem is_polyhedron_finCoordinateSet_corner
    (abar : I → N → ℚ)
    (bbar : I → ℚ)
    (h_affine : affineSpanHasMixedIntegerPoint abar bbar) :
    is_polyhedron (ReasLib.finCoordinateSet (corner abar bbar)) := by
  have _ := h_affine
  let e :
      Fin (Fintype.card (Sum I N)) ≃ Fin (Fintype.card I + Fintype.card N) :=
    (Fintype.equivFin (Sum I N)).symm.trans
      (coordinateEquiv (I := I) (N := N)).symm
  let Ptab : Set (MixedRealPoint (Fintype.card I) (Fintype.card N)) :=
    toMixedPointEquiv '' rationalTableauCornerRelaxation abar bbar
  have hPtab : is_rational_mixed_polyhedron Ptab := by
    rcases exists_rationalMixedPolyhedron_eq_image_relaxation
        (I := I) (N := N) abar bbar with ⟨m, A, G, b, hPtabEq⟩
    -- The transported relaxation already has an explicit rational mixed-system presentation.
    exact is_rational_mixed_polyhedron_iff.2 ⟨m, A, G, b, hPtabEq⟩
  have hHullMixed :
      is_rational_mixed_polyhedron
        (toMixedPointEquiv '' corner abar bbar) := by
    -- Apply the mixed-integer hull theorem to the transported corner relaxation.
    rw [toMixedPoint_image_corner (I := I) (N := N) abar bbar]
    exact mixed_integer_hull_is_rational_mixed_polyhedron Ptab hPtab
  have hFlatPoly :
      is_polyhedron
        ((Fin.appendEquiv (Fintype.card I) (Fintype.card N)) ''
          (toMixedPointEquiv '' corner abar bbar)) := by
    have hFlatRat :
        is_rational_polyhedron
          ((Fin.appendEquiv (Fintype.card I) (Fintype.card N)) ''
            (toMixedPointEquiv '' corner abar bbar)) := by
      simpa [is_rational_mixed_polyhedron] using hHullMixed
    rcases hFlatRat with ⟨m, A, b, hFlatEq⟩
    exact ⟨m, A.map (Rat.castHom ℝ), fun i ↦ (b i : ℝ), hFlatEq⟩
  have hReindexed :
      is_polyhedron
        ((LinearEquiv.funCongrLeft ℝ ℝ e) ''
          ((Fin.appendEquiv (Fintype.card I) (Fintype.card N)) ''
            (toMixedPointEquiv '' corner abar bbar))) := by
    -- Reindex the split flattening into the canonical finite coordinate order.
    exact linearImage_isPolyhedron_of_polyhedron (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap _
      hFlatPoly
  -- The composed reindexing gives the canonical finite-coordinate image.
  have hCompose :
      (fun x : Sum I N → ℝ ↦
        (LinearMap.funLeft ℝ ℝ ⇑e)
          (Fin.appendEquiv (Fintype.card I) (Fintype.card N) (toMixedPointEquiv x))) =
      (fun x : Sum I N → ℝ ↦
        (LinearMap.funLeft ℝ ℝ ⇑(Fintype.equivFin (I ⊕ N)).symm) x) := by
    funext x
    ext t
    rw [appendEquiv_toMixedPointEquiv (I := I) (N := N) x]
    simp [e, coordinateEquiv, LinearEquiv.funCongrLeft, LinearMap.funLeft]
  change is_polyhedron ((fun x : Sum I N → ℝ ↦
    (LinearMap.funLeft ℝ ℝ ⇑(Fintype.equivFin (I ⊕ N)).symm) x) '' corner abar bbar)
  simpa [Set.image_image, hCompose] using hReindexed

end Polyhedrality

/-- If the affine hull of `P(B)` contains a point of the tableau-coordinate
mixed-integer lattice `ℤ^p × ℝ^(n - p)`, then `corner(B)` has affine dimension `|N|`. -/
theorem finrank_direction_affineSpan_corner
    (abar : I → N → ℚ)
    (bbar : I → ℚ)
    [Finite I]
    (h_affine : affineSpanHasMixedIntegerPoint abar bbar) :
    Module.finrank ℝ (affineSpan ℝ (corner abar bbar)).direction =
      Fintype.card N := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  rcases
      exists_mixedIntegerPoint_mem_relaxation
        (I := I) (N := N) abar bbar h_affine with
    ⟨x0, hx0_relax, hx0_lattice⟩
  let Hcorner : AffineSubspace ℝ (Sum I N → ℝ) :=
    affineSpan ℝ (corner abar bbar)
  have hray :
      ∀ j : N, ray (fun i j ↦ (abar i j : ℝ)) j ∈ Hcorner.direction := by
    intro j
    simpa [Hcorner] using
      ray_mem_direction_affineSpan_corner
        (I := I) (N := N) abar bbar hx0_relax hx0_lattice j
  have hspan_le :
      Submodule.span ℝ (Set.range (ray (fun i j ↦ (abar i j : ℝ)))) ≤ Hcorner.direction := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact hray j
  have hlower :
      Fintype.card N ≤ Module.finrank ℝ Hcorner.direction := by
    calc
      Fintype.card N
          = Module.finrank ℝ (Submodule.span ℝ (Set.range (ray (fun i j ↦ (abar i j : ℝ))))) := by
              symm
              simpa using finrank_span_eq_card (linearIndependent_ray (fun i j ↦ (abar i j : ℝ)))
      _ ≤ Module.finrank ℝ Hcorner.direction := by
            exact Submodule.finrank_mono hspan_le
  have hcorner_subset_tableau :
      corner abar bbar ⊆ affineHull (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) := by
    rw [corner_eq_convexHull]
    refine convexHull_min ?_ (affineHull (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ))).convex
    intro x hx
    exact relaxation_subset_affineHull (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) hx.1
  have hcorner_le :
      Hcorner ≤ affineHull (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)) := by
    exact affineSpan_le.2 hcorner_subset_tableau
  have hupper :
      Module.finrank ℝ Hcorner.direction ≤ Fintype.card N := by
    calc
      Module.finrank ℝ Hcorner.direction
          ≤ Module.finrank ℝ (affineHull (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ))).direction := by
              exact Submodule.finrank_mono (AffineSubspace.direction_le hcorner_le)
      _ = Module.finrank ℝ
            (affineSpan ℝ (rationalTableauCornerRelaxation abar bbar)).direction := by
              change _ = Module.finrank ℝ
                (affineSpan ℝ
                  (relaxation (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ)))).direction
              rw [affineSpan_relaxation_eq_affineHull]
      _ = Fintype.card N := by
            exact finrank_direction_affineSpan_relaxation (fun i j ↦ (abar i j : ℝ)) (fun i ↦ (bbar i : ℝ))
  exact le_antisymm hupper hlower

/-- If the affine hull of `P(B)` contains no point of the tableau-coordinate
mixed-integer lattice `ℤ^p × ℝ^(n - p)`, then `corner(B)` is empty. -/
theorem corner_eq_empty_of_not_affineSpanHasMixedIntegerPoint
    (abar : I → N → ℚ)
    (bbar : I → ℚ)
    (h_affine : ¬ affineSpanHasMixedIntegerPoint abar bbar) :
    corner abar bbar = ∅ := by
  -- Any mixed-integer tableau-feasible point already lies in the affine hull of the tableau
  -- relaxation, so the assumption rules out every generator of the hull.
  rw [corner_eq_convexHull]
  have hGeneratorsEmpty :
      rationalTableauCornerRelaxation abar bbar ∩ tableau_mixed_integer_lattice = ∅ := by
    ext x
    constructor
    · intro hx
      have hx_aff :
          x ∈ affineSpan ℝ (rationalTableauCornerRelaxation abar bbar) :=
        subset_affineSpan ℝ _ hx.1
      exact False.elim <| h_affine ⟨x, hx_aff, hx.2⟩
    · intro hx
      simp at hx
  rw [hGeneratorsEmpty]
  exact convexHull_empty

end ReasLib.Tableau
