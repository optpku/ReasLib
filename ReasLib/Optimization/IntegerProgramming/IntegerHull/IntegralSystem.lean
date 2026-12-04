/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/


module

public import ReasLib.Optimization.IntegerProgramming.IntegerHull.Polyhedral
public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.LinearProgramming
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Analysis.Convex.RecessionCone.Dimension
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.Optimization.IntegerProgramming.CommonDenominator
import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron
import ReasLib.Optimization.IntegerProgramming.IntegralPresentation
import ReasLib.Optimization.LinearProgramming.AffineHull
import ReasLib.Optimization.LinearProgramming.Duality
import all ReasLib.Optimization.LinearProgramming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Integral inequalities for the integer hull

A nonempty rational polyhedron whose affine span contains an integer point admits
an integral inequality system defining its integer hull within that span. Each
row is nonconstant on the affine span, and its linear functional is bounded
above on the original polyhedron. The existence proof also covers an empty
integer hull.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.2.
-/

public section

open scoped IntegerVectorNotation Matrix Pointwise

namespace IntegerHull

variable {n : ℕ}

/-- An integral matrix system cuts out the integer hull of `P` inside its affine span.
Each row is nonconstant along the affine direction and has a real upper bound valid on `P`. -/
@[expose] def IsIntegralSystem
    (P : Set (Fin n → ℝ)) {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Prop :=
  IntegerHull.hull P =
      primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) ∩
        (affineSpan ℝ P : Set (Fin n → ℝ)) ∧
    (∀ i : Fin m,
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ P).direction ∧
          (fun j : Fin n ↦ (A i j : ℝ)) ⬝ᵥ y ≠ 0) ∧
    ∀ i : Fin m,
      ∃ d : ℝ, is_valid_inequality P (fun j : Fin n ↦ (A i j : ℝ)) d

/-- An integral system describes the integer hull on the affine span, has a nonzero slope along
some affine direction in each row, and admits a valid bound on the original set for each row. -/
theorem isIntegralSystem_iff
    {P : Set (Fin n → ℝ)}
    {m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} :
    IsIntegralSystem P A b ↔
      IntegerHull.hull P =
          primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) ∩
            (affineSpan ℝ P : Set (Fin n → ℝ)) ∧
        (∀ i : Fin m,
          ∃ y : Fin n → ℝ,
            y ∈ (affineSpan ℝ P).direction ∧
              (fun j : Fin n ↦ (A i j : ℝ)) ⬝ᵥ y ≠ 0) ∧
        ∀ i : Fin m,
          ∃ d : ℝ, is_valid_inequality P (fun j : Fin n ↦ (A i j : ℝ)) d :=
  Iff.rfl

variable {P : Set (Fin n → ℝ)} {m : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} in
/-- The real cast of an integral system cuts out the integer hull inside the affine span. -/
theorem IsIntegralSystem.hull_eq (h : IsIntegralSystem P A b) :
    hull P =
      primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) ∩
        (affineSpan ℝ P : Set (Fin n → ℝ)) :=
  (isIntegralSystem_iff.mp h).1

variable {P : Set (Fin n → ℝ)} {m : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} in
/-- Each row has nonzero dot product with some vector in the direction of the affine span. -/
theorem IsIntegralSystem.row_not_orthogonal (h : IsIntegralSystem P A b) (i : Fin m) :
    ∃ y : Fin n → ℝ, y ∈ (affineSpan ℝ P).direction ∧
      (fun j : Fin n ↦ (A i j : ℝ)) ⬝ᵥ y ≠ 0 :=
  (isIntegralSystem_iff.mp h).2.1 i

variable {P : Set (Fin n → ℝ)} {m : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} in
/-- Each row admits a real upper bound that is valid on the original set. -/
theorem IsIntegralSystem.row_valid (h : IsIntegralSystem P A b) (i : Fin m) :
    ∃ d : ℝ, is_valid_inequality P (fun j : Fin n ↦ (A i j : ℝ)) d :=
  (isIntegralSystem_iff.mp h).2.2 i

/-- A linear form that vanishes on the direction of `aff(P)` is constant on
`aff(P)`. -/
private theorem dotProduct_eq_on_affineSpan
    (P : Set (Fin n → ℝ))
    {c x x₀ : Fin n → ℝ}
    (hc :
      ∀ y : Fin n → ℝ, y ∈ (affineSpan ℝ P).direction → c ⬝ᵥ y = 0)
    (hx : x ∈ (affineSpan ℝ P : Set (Fin n → ℝ)))
    (hx₀ : x₀ ∈ (affineSpan ℝ P : Set (Fin n → ℝ))) :
    c ⬝ᵥ x = c ⬝ᵥ x₀ := by
  -- The difference of two affine-span points lies in the direction subspace.
  have hdir : x - x₀ ∈ (affineSpan ℝ P).direction := by
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx₀]
    simpa [vsub_eq_sub] using hx
  have hzero : c ⬝ᵥ (x - x₀) = 0 := hc (x - x₀) hdir
  -- Expanding the dot product over the difference shows the two values coincide.
  have hdot : c ⬝ᵥ (x - x₀) = c ⬝ᵥ x - c ⬝ᵥ x₀ := by
    simp [dotProduct_sub]
  linarith

/-- A linear form with nonpositive slope along every recession direction of a nonempty
rational polyhedron has a valid upper bound on that polyhedron. -/
private theorem exists_valid_bound_of_nonpositive_on_recession
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    {c : Fin n → ℝ}
    (hc :
      ∀ r : Fin n → ℝ, r ∈ recessionCone ℝ P → c ⬝ᵥ r ≤ 0) :
    ∃ d : ℝ, is_valid_inequality P c d := by
  rcases hP_rational with ⟨m, A, b, hP_eq⟩
  have hPoly_nonempty :
      Set.Nonempty (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) := by
    simpa [hP_eq] using! hP_nonempty
  have hDual_nonempty :
      Set.Nonempty (dual_feasible_region (A.map (Rat.castHom ℝ)) c) := by
    refine
      (LinearProgramming.dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions
        (A.map (Rat.castHom ℝ)) c).2 ?_
    intro r hr
    have hrP :
        r ∈ recessionCone ℝ
          (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) := by
      rw [polyhedron_recessionCone_eq_homogeneous_solution_set
        (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) hPoly_nonempty]
      exact hr
    exact hc r (by simpa [hP_eq] using! hrP)
  obtain ⟨xStar, hxStar, hGreatest⟩ :=
    linear_programming_duality_primal_optimum_exists
      (A.map (Rat.castHom ℝ))
      (fun i ↦ (b i : ℝ))
      c
      (by simpa [primal_feasible_region] using! hPoly_nonempty)
      hDual_nonempty
  refine ⟨c ⬝ᵥ xStar, is_valid_inequality_iff.mpr ?_⟩
  intro x hx
  -- The primal optimum returned by LP duality bounds every feasible point.
  exact hGreatest.2 ⟨x, by simpa only [hP_eq] using hx, rfl⟩

/-- A nonempty integer hull of a nonempty rational polyhedron has an affine-relative integral
system, obtained by clearing denominators and discarding rows constant on the affine span. -/
private theorem exists_integral_system_of_hull_nonempty
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (hPI_nonempty : (IntegerHull.hull P).Nonempty) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℤ, ∃ b : Fin m → ℤ,
      IsIntegralSystem P A b := by
  have hHull_rational : is_rational_polyhedron (IntegerHull.hull P) :=
    is_rational_polyhedron_hull P hP_rational
  have hHull_recession :
      recessionCone ℝ (IntegerHull.hull P) = recessionCone ℝ P :=
    recessionCone_hull_eq P hP_nonempty hP_rational hPI_nonempty
  rcases hHull_rational with ⟨mQ, AQ, bQ, hHull_eqQ⟩
  rcases RationalMatrixPolyhedron.exists_int_system AQ bQ with
    ⟨Aint, bint, hInt_eq⟩
  have hHull_eq_int :
      IntegerHull.hull P =
        primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)) := by
    -- First package the rational presentation as `rational_matrix_polyhedron`, then clear
    -- denominators rowwise.
    calc
      IntegerHull.hull P = rational_matrix_polyhedron AQ bQ := by
        simpa [rational_matrix_polyhedron] using hHull_eqQ
      _ = primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)) := hInt_eq
  classical
  obtain ⟨x₀, hx₀_hull⟩ := hPI_nonempty
  have hx₀_aff : x₀ ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) :=
    hull_subset_affineSpan P hx₀_hull
  have hx₀_poly :
      x₀ ∈ primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)) := by
    simpa [hHull_eq_int] using hx₀_hull
  let keptRows :=
    {i : Fin mQ //
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ P).direction ∧
          (fun j : Fin n ↦ (Aint i j : ℝ)) ⬝ᵥ y ≠ 0}
  let e : Fin (Fintype.card keptRows) ≃ keptRows := (Fintype.equivFin keptRows).symm
  let A : Matrix (Fin (Fintype.card keptRows)) (Fin n) ℤ :=
    fun i j ↦ Aint (e i).1 j
  let b : Fin (Fintype.card keptRows) → ℤ :=
    fun i ↦ bint (e i).1
  refine ⟨Fintype.card keptRows, A, b, ?_⟩
  refine isIntegralSystem_iff.mpr ⟨?_, ?_, ?_⟩
  · -- Rows constant on the affine span are satisfied at every point of that span.
    ext x
    constructor
    · intro hx
      refine ⟨?_, hull_subset_affineSpan P hx⟩
      rw [mem_primal_feasible_region_iff]
      intro i
      have hx_full :
          x ∈ primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun j ↦ (bint j : ℝ)) := by
        simpa [hHull_eq_int] using hx
      exact by
        simpa [A, b, e] using! ((mem_primal_feasible_region_iff _ _ _).mp hx_full) (e i).1
    · rintro ⟨hx_keep, hx_aff⟩
      have hx_full :
          x ∈ primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)) := by
        rw [mem_primal_feasible_region_iff]
        intro i
        by_cases hi :
            ∃ y : Fin n → ℝ,
              y ∈ (affineSpan ℝ P).direction ∧
                (fun j : Fin n ↦ (Aint i j : ℝ)) ⬝ᵥ y ≠ 0
        · let ikeep : keptRows := ⟨i, hi⟩
          have hx_keep' := ((mem_primal_feasible_region_iff _ _ _).mp hx_keep) (e.symm ikeep)
          calc
            ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i
                = ((A.map (Int.castRingHom ℝ)) *ᵥ x) (e.symm ikeep) := by
                    simp [A, e, ikeep, Matrix.mulVec]
            _ ≤ (b (e.symm ikeep) : ℝ) := hx_keep'
            _ = (bint i : ℝ) := by
                  simp [b, e, ikeep]
        · have hi_const :
              ∀ y : Fin n → ℝ,
                y ∈ (affineSpan ℝ P).direction →
                  (fun j : Fin n ↦ (Aint i j : ℝ)) ⬝ᵥ y = 0 := by
            intro y hy
            by_contra hy_ne
            exact hi ⟨y, hy, hy_ne⟩
          have hsame :
              (fun j : Fin n ↦ (Aint i j : ℝ)) ⬝ᵥ x =
                (fun j : Fin n ↦ (Aint i j : ℝ)) ⬝ᵥ x₀ :=
            dotProduct_eq_on_affineSpan
              P hi_const hx_aff hx₀_aff
          have hx₀_row :
              ((Aint.map (Int.castRingHom ℝ)) *ᵥ x₀) i ≤ (bint i : ℝ) :=
            ((mem_primal_feasible_region_iff _ _ _).mp hx₀_poly) i
          calc
            ((Aint.map (Int.castRingHom ℝ)) *ᵥ x) i
                = (fun j : Fin n ↦ (Aint i j : ℝ)) ⬝ᵥ x := by
                    simp [Matrix.mulVec]
            _ = (fun j : Fin n ↦ (Aint i j : ℝ)) ⬝ᵥ x₀ := hsame
            _ = ((Aint.map (Int.castRingHom ℝ)) *ᵥ x₀) i := by
                  simp [Matrix.mulVec]
            _ ≤ (bint i : ℝ) := hx₀_row
      simpa [hHull_eq_int] using hx_full
  · intro i
    -- The retained-row index was defined exactly by nonorthogonality to `aff(P)`.
    rcases (e i).2 with ⟨y, hy, hy_ne⟩
    refine ⟨y, hy, ?_⟩
    simpa [A, e] using hy_ne
  · intro i
    let c : Fin n → ℝ := fun j ↦ (Aint (e i).1 j : ℝ)
    have hHull_nonempty : (IntegerHull.hull P).Nonempty := ⟨x₀, hx₀_hull⟩
    have hvalid_hull : is_valid_inequality (IntegerHull.hull P) c ((bint (e i).1 : ℤ) : ℝ) := by
      apply is_valid_inequality_iff.mpr
      intro x hx
      have hx_poly :
          x ∈ primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun j ↦ (bint j : ℝ)) := by
        simpa [hHull_eq_int] using hx
      exact ((mem_primal_feasible_region_iff _ _ _).mp hx_poly) (e i).1
    have hnonpos :
        ∀ r : Fin n → ℝ, r ∈ recessionCone ℝ P → c ⬝ᵥ r ≤ 0 := by
      intro r hr
      have hr_hull : r ∈ recessionCone ℝ (IntegerHull.hull P) := by
        simpa [hHull_recession] using hr
      exact validIneq_nonpositive_on_recessionCone hHull_nonempty hvalid_hull hr_hull
    obtain ⟨d, hd⟩ :=
      exists_valid_bound_of_nonpositive_on_recession P hP_nonempty hP_rational hnonpos
    refine ⟨d, ?_⟩
    simpa [A, e, c] using hd

/-- If a nonempty rational polyhedron has no integer points but its affine span contains one,
some affine direction lies outside the linear span of its recession cone. -/
private theorem exists_direction_outside_recession_span
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_affine_integer :
      ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ ℤ^n).Nonempty)
    (hPI_empty : IntegerHull.hull P = ∅) :
    ∃ y : Fin n → ℝ,
      y ∈ (affineSpan ℝ P).direction ∧
        y ∉ Submodule.span ℝ (recessionCone ℝ P) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (recessionCone ℝ P)
  let D : Submodule ℝ (Fin n → ℝ) := (affineSpan ℝ P).direction
  have hKD : K ≤ D := by
    -- Every recession direction lies in the affine direction, so the same holds for its span.
    rw [Submodule.span_le]
    intro r hr
    rcases hP_rational with ⟨m, A, b, hP_eq⟩
    have hr' :
        r ∈ recessionCone ℝ
          (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) := by
      simpa [hP_eq] using! hr
    have hdir' :
        r ∈
          (affineSpan ℝ
            (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)))).direction :=
      recessionCone_subset_affineSpan_direction
        (A.map (Rat.castHom ℝ))
        (fun i ↦ (b i : ℝ))
        (by simpa [hP_eq] using! hP_nonempty)
        hr'
    simpa [K, D, hP_eq] using! hdir'
  have hdim_lt :
      Module.finrank ℝ K < Module.finrank ℝ D := by
    simpa [K, D, recessionConeDim, polyhedronDim] using
      IntegerHull.recessionDim_lt_affineDim_of_empty
        P hP_nonempty hP_rational h_affine_integer hPI_empty
  have hD_not_le_K : ¬ D ≤ K := by
    intro hDK
    have hDK_eq : D = K := le_antisymm hDK hKD
    have hdim_eq : Module.finrank ℝ K = Module.finrank ℝ D := by
      rw [hDK_eq]
    exact (Nat.ne_of_lt hdim_lt) hdim_eq
  -- A strict finrank gap gives an actual direction vector that escapes the recession span.
  by_contra hno
  apply hD_not_le_K
  intro y hyD
  by_contra hyK
  exact hno ⟨y, hyD, hyK⟩

/-- If `0 ∈ S`, then every point of `affineSpan ℝ S` already lies in the
linear span of `S`. -/
private theorem affineSpan_subset_span_of_zero_mem
    (S : Set (Fin n → ℝ))
    (h0S : (0 : Fin n → ℝ) ∈ S) :
    (affineSpan ℝ S : Set (Fin n → ℝ)) ⊆ Submodule.span ℝ S :=
  (affineSpan_eq_span_of_zero_mem (𝕜 := ℝ) h0S).subset

/-- A point outside the span of a homogeneous rational polyhedron violates
some implicit-equality row of its defining system. -/
private theorem exists_implicit_row_ne_zero
    {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    {y : Fin n → ℝ}
    (hy :
      y ∉ Submodule.span ℝ
        (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun _ ↦ (0 : ℝ)))) :
    ∃ i : {i // i ∈ implicit_equality_indices (A.map (Rat.castHom ℝ)) (fun _ ↦ (0 : ℝ))},
      ((implicit_equality_matrix (A.map (Rat.castHom ℝ)) (fun _ ↦ (0 : ℝ))) *ᵥ y) i ≠ 0 := by
  let B : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.castHom ℝ)
  let C : Set (Fin n → ℝ) := primal_feasible_region B (fun _ ↦ (0 : ℝ))
  have h0C : (0 : Fin n → ℝ) ∈ C := by
    -- The homogeneous system is always feasible at the origin.
    change B *ᵥ (0 : Fin n → ℝ) ≤ fun _ ↦ (0 : ℝ)
    intro i
    simp
  by_contra hno
  push Not at hno
  have hyImplicit :
      implicit_equality_matrix B (fun _ ↦ (0 : ℝ)) *ᵥ y =
        implicit_equality_rhs B (fun _ ↦ (0 : ℝ)) := by
    -- If every implicit row vanishes on `y`, then `y` satisfies the implicit subsystem.
    funext i
    have hi_zero :
        ((implicit_equality_matrix B (fun _ ↦ (0 : ℝ))) *ᵥ y) i = 0 := hno i
    simpa [implicit_equality_rhs_apply] using hi_zero
  have hyAff : y ∈ (affineSpan ℝ C : Set (Fin n → ℝ)) := by
    -- The implicit-equality characterization identifies the affine hull of a polyhedron with its implicit equalities.
    exact (LinearProgramming.affineSpan_primal_eq_implicit_eq_set B (fun _ ↦ (0 : ℝ))).symm.subset hyImplicit
  exact hy (affineSpan_subset_span_of_zero_mem C h0C hyAff)

/-- For a nonempty rational polyhedron with empty integer hull and an integer point in its
affine span, a rational row vanishes on the recession cone but has nonzero slope along some
affine direction. -/
private theorem exists_rational_row_orthogonal_to_recession
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_affine_integer :
      ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ ℤ^n).Nonempty)
    (hPI_empty : IntegerHull.hull P = ∅) :
    ∃ aQ : Fin n → ℚ,
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ P).direction ∧
          (fun i ↦ (aQ i : ℝ)) ⬝ᵥ y ≠ 0 ∧
          ∀ r : Fin n → ℝ,
            r ∈ recessionCone ℝ P → (fun i ↦ (aQ i : ℝ)) ⬝ᵥ r = 0 := by
  obtain ⟨y, hyD, hyK⟩ :=
    exists_direction_outside_recession_span
      P hP_nonempty hP_rational h_affine_integer hPI_empty
  rcases hP_rational with ⟨m, A, b, hP_eq⟩
  let B : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.castHom ℝ)
  let C : Set (Fin n → ℝ) := primal_feasible_region B (fun _ ↦ (0 : ℝ))
  have hP_nonempty_poly :
      Set.Nonempty (primal_feasible_region B (fun i ↦ (b i : ℝ))) := by
    simpa [B, hP_eq] using! hP_nonempty
  have hrec_eq : recessionCone ℝ P = C := by
    -- Rewrite the recession cone through the homogeneous system attached to a rational
    -- presentation of `P`.
    calc
      recessionCone ℝ P = recessionCone ℝ (primal_feasible_region B (fun i ↦ (b i : ℝ))) := by
        simp [B, hP_eq] <;> rfl
      _ = {r : Fin n → ℝ | B *ᵥ r ≤ 0} := by
        rw [polyhedron_recessionCone_eq_homogeneous_solution_set B (fun i ↦ (b i : ℝ))
          hP_nonempty_poly]
      _ = {r : Fin n → ℝ | B *ᵥ r ≤ fun _ ↦ (0 : ℝ)} := by
        ext r
        constructor <;> intro hr <;> simpa using! hr
      _ = C := by
        rfl
  have hyC :
      y ∉ Submodule.span ℝ C := by
    simpa [C, hrec_eq] using hyK
  obtain ⟨i, hi_nonzero⟩ := exists_implicit_row_ne_zero A hyC
  refine ⟨A i.1, y, hyD, ?_, ?_⟩
  · -- A violating implicit row gives a rational separator for the recession span.
    have hrow_nonzero : (B *ᵥ y) i.1 ≠ 0 := by
      simpa [implicit_equality_mulVec_apply] using! hi_nonzero
    simpa [B, Matrix.mulVec, dotProduct] using hrow_nonzero
  · intro r hr
    have hi_imp : is_implicit_equality B (fun _ ↦ (0 : ℝ)) i.1 :=
      (mem_implicit_equality_indices_iff B (fun _ ↦ (0 : ℝ)) i.1).1 i.2
    have hrC : r ∈ C := by
      simpa [hrec_eq, C] using hr
    have hrow_zero : (B *ᵥ r) i.1 = 0 := by
      -- Implicit rows vanish on every recession direction because the homogeneous system has
      -- right-hand side `0`.
      have hr_le : B *ᵥ r ≤ fun _ ↦ (0 : ℝ) := by
        simpa [C, mem_primal_feasible_region_iff] using! hrC
      simpa using hi_imp hr_le
    simpa [B, Matrix.mulVec, dotProduct] using hrow_zero

/-- If a nonempty rational polyhedron has an integer point in its affine span but has empty
integer hull, opposite integral rows with contradictory bounds give an affine-relative
integral system. Each row has its own valid bound on the original polyhedron. -/
private theorem exists_integral_system_of_hull_eq_empty
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_affine_integer :
      ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ ℤ^n).Nonempty)
    (hPI_empty : IntegerHull.hull P = ∅) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℤ, ∃ b : Fin m → ℤ,
      IsIntegralSystem P A b := by
  obtain ⟨aQ, y, hy_dir, hay_ne_zero, haQ_rec⟩ :=
    exists_rational_row_orthogonal_to_recession
      P hP_nonempty hP_rational h_affine_integer hPI_empty
  rcases h_affine_integer with ⟨z, hz_aff, hz_int⟩
  rcases (mem_integerVectors_iff (x := z)).1 hz_int with ⟨zInt, hzInt_eq⟩
  let d : ℕ := rational_vector_common_denominator aQ
  let a : Fin n → ℤ := common_denominator_scaled_vector aQ
  let aReal : Fin n → ℝ := fun i ↦ (a i : ℝ)
  let A : Matrix (Fin 2) (Fin n) ℤ :=
    fun i j ↦ if i = 0 then a j else -a j
  let b : Fin 2 → ℤ :=
    fun i ↦ if i = 0 then a ⬝ᵥ zInt - 1 else -(a ⬝ᵥ zInt)
  have hd_ne_zero : d ≠ 0 :=
    rational_vector_common_denominator_ne_zero aQ
  have hd_real_ne_zero : (d : ℝ) ≠ 0 := by
    exact_mod_cast hd_ne_zero
  have haReal_eq :
      aReal = (d : ℝ) • fun i ↦ (aQ i : ℝ) := by
    simpa [aReal, a] using common_denominator_scaled_vector_eq_smul_real aQ
  have haReal_ne : aReal ≠ 0 := by
    -- Clearing denominators preserves nonzeroness because the common denominator is positive.
    intro hzero
    rw [haReal_eq] at hzero
    have haQ_zero : (fun i ↦ (aQ i : ℝ)) = 0 :=
      (smul_eq_zero.mp hzero).resolve_left hd_real_ne_zero
    exact hay_ne_zero (by simp [haQ_zero])
  have hayReal_ne_zero : aReal ⬝ᵥ y ≠ 0 := by
    rw [haReal_eq]
    intro hzero
    apply hay_ne_zero
    have hscaled_zero :
        (d : ℝ) * ((fun i ↦ (aQ i : ℝ)) ⬝ᵥ y) = 0 := by
      simpa [dotProduct, Finset.mul_sum, mul_assoc] using hzero
    exact (mul_eq_zero.mp hscaled_zero).resolve_left hd_real_ne_zero
  have haReal_rec :
      ∀ r : Fin n → ℝ, r ∈ recessionCone ℝ P → aReal ⬝ᵥ r = 0 := by
    intro r hr
    calc
      aReal ⬝ᵥ r = ((d : ℝ) • fun i ↦ (aQ i : ℝ)) ⬝ᵥ r := by rw [haReal_eq]
      _ = (d : ℝ) * ((fun i ↦ (aQ i : ℝ)) ⬝ᵥ r) := by
            simp [dotProduct, Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [haQ_rec r hr, mul_zero]
  have hz_dot :
      aReal ⬝ᵥ z = ((a ⬝ᵥ zInt : ℤ) : ℝ) := by
    rw [hzInt_eq]
    simp [aReal, dotProduct]
  refine ⟨2, A, b, ?_⟩
  refine isIntegralSystem_iff.mpr ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      simp [hPI_empty] at hx
    · rintro ⟨hx_poly, -⟩
      have hx0 : ((A.map (Int.castRingHom ℝ)) *ᵥ x) 0 ≤ (b 0 : ℝ) :=
        ((mem_primal_feasible_region_iff _ _ _).mp hx_poly) 0
      have hx1 : ((A.map (Int.castRingHom ℝ)) *ᵥ x) 1 ≤ (b 1 : ℝ) :=
        ((mem_primal_feasible_region_iff _ _ _).mp hx_poly) 1
      have hx0' : aReal ⬝ᵥ x ≤ ((a ⬝ᵥ zInt : ℤ) : ℝ) - 1 := by
        simpa [A, b, aReal, Matrix.mulVec, dotProduct] using hx0
      have hx1' : ((a ⬝ᵥ zInt : ℤ) : ℝ) ≤ aReal ⬝ᵥ x := by
        have hx1'' := hx1
        simp [A, b, Matrix.mulVec, dotProduct] at hx1''
        simpa [aReal, dotProduct] using hx1''
      exfalso
      have hx0'' : aReal ⬝ᵥ x < ((a ⬝ᵥ zInt : ℤ) : ℝ) := by
        have hstep : ((a ⬝ᵥ zInt : ℤ) : ℝ) - 1 < ((a ⬝ᵥ zInt : ℤ) : ℝ) := by
          norm_num
        exact lt_of_le_of_lt hx0' hstep
      exact (not_lt_of_ge hx1') hx0''
  · intro i
    -- Each of the two contradictory rows uses the same affine-direction witness `y`.
    refine ⟨y, hy_dir, ?_⟩
    fin_cases i
    · simpa [A, aReal] using hayReal_ne_zero
    · have hrow1 :
          (fun j : Fin n ↦ (A 1 j : ℝ)) = fun j ↦ -(aReal j) := by
        funext j
        simp [A, aReal]
      change (fun j : Fin n ↦ (A 1 j : ℝ)) ⬝ᵥ y ≠ 0
      rw [hrow1]
      simpa [dotProduct, Finset.sum_neg_distrib] using neg_ne_zero.mpr hayReal_ne_zero
  · intro i
    fin_cases i
    · obtain ⟨δ, hδ⟩ :=
        exists_valid_bound_of_nonpositive_on_recession
          P hP_nonempty hP_rational
          (c := aReal)
          (fun r hr ↦ by simp [haReal_rec r hr])
      refine ⟨δ, ?_⟩
      change is_valid_inequality P aReal δ
      exact hδ
    · obtain ⟨δ, hδ⟩ :=
        exists_valid_bound_of_nonpositive_on_recession
          P hP_nonempty hP_rational
          (c := fun j ↦ -(aReal j))
          (fun r hr ↦ by
            have hzero := haReal_rec r hr
            have hneg_zero : (fun j ↦ -(aReal j)) ⬝ᵥ r = 0 := by
              simpa [dotProduct, Finset.sum_neg_distrib, hzero]
            exact le_of_eq hneg_zero)
      have hrow1 :
          (fun j : Fin n ↦ (A 1 j : ℝ)) = fun j ↦ -(aReal j) := by
        funext j
        simp [A, aReal]
      refine ⟨δ, ?_⟩
      simpa [hrow1] using hδ

/-- A nonempty rational polyhedron whose affine span contains an integer point admits an
integral system defining its integer hull inside that span. Every row has a nonzero slope along
some affine direction and admits a real upper bound valid on the original polyhedron. -/
theorem exists_integral_system
    (P : Set (Fin n → ℝ))
    (hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_affine_integer :
      ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ ℤ^n).Nonempty) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℤ, ∃ b : Fin m → ℤ,
      IsIntegralSystem P A b := by
  classical
  by_cases hPI_empty : IntegerHull.hull P = ∅
  · exact
      exists_integral_system_of_hull_eq_empty
        (n := n) P hP_nonempty hP_rational h_affine_integer hPI_empty
  · have hPI_nonempty : (IntegerHull.hull P).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hPI_empty
    exact
      exists_integral_system_of_hull_nonempty
        (n := n) P hP_nonempty hP_rational hPI_nonempty

end IntegerHull
