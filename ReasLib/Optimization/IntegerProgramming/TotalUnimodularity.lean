/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

public import ReasLib.Optimization.IntegerProgramming.NonnegativePolyhedron
public import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron
public import ReasLib.LinearAlgebra.Matrix.IntegerUnimodular
public import ReasLib.LinearAlgebra.Matrix.TotalUnimodular
public import ReasLib.LinearAlgebra.Matrix.Cramer
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Vertex

/-!
# Total unimodularity and integral polyhedra

The Hoffman–Kruskal theorem characterizes total unimodularity of an integer
matrix `A` by integrality of `{x | A x ≤ b, x ≥ 0}` for every integral right-hand
side `b`. A totally unimodular matrix forces vertices to be integral, while a
violating minor gives an integral right-hand side with a fractional vertex.

For a real right-hand side, flooring each entry yields a polyhedron equal to
the convex hull of the original nonnegative integer feasible points.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.2 and 4.12.
-/

public section

open scoped BigOperators Matrix
open ReasLib.Optimization.IntegerProgramming

section
variable {m n : ℕ}

/-- Total unimodularity of `A` implies total unimodularity of the stacked
matrix `[A ; -I]`. -/
lemma nonnegative_constraint_matrix_isTotallyUnimodular
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsTotallyUnimodular) :
    (nonnegativeConstraintMatrix A).IsTotallyUnimodular := by
  have hRows :
      (Matrix.fromRows A (-(1 : Matrix (Fin n) (Fin n) ℤ))).IsTotallyUnimodular := by
    refine hA.fromRows_unitlike ?_
    intro _ i
    refine ⟨i, SignType.neg, ?_⟩
    ext j
    by_cases h : j = i
    · subst h
      simp
    · have h' : ¬ i = j := by
        simpa [eq_comm] using h
      simp [h, h']
  simpa [nonnegativeConstraintMatrix] using
    (Matrix.reindex_isTotallyUnimodular
      (Matrix.fromRows A (-(1 : Matrix (Fin n) (Fin n) ℤ)))
      finSumFinEquiv (Equiv.refl (Fin n))).2 hRows

/-- If the rows of a square matrix span the ambient space, then the
homogeneous system `M x = 0` has only the zero solution. -/
private lemma eq_zero_of_mulVec_eq_zero_of_row_span_eq_top
    {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ}
    {x : Fin k → ℝ}
    (hspan : Submodule.span ℝ (Set.range fun i : Fin k ↦ M i) = ⊤)
    (hx : M *ᵥ x = 0) :
    x = 0 := by
  ext j
  have hdot_zero :
      ∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ M i), w ⬝ᵥ x = 0 := by
    intro w hw
    -- Every generator row vanishes on `x`, and the property is stable under linear combinations.
    induction hw using Submodule.span_induction with
    | mem w hw =>
        rcases hw with ⟨i, rfl⟩
        simpa [Matrix.mulVec, dotProduct] using congrFun hx i
    | zero =>
        simp [dotProduct]
    | add u v hu hv ihu ihv =>
        calc
          (u + v) ⬝ᵥ x = u ⬝ᵥ x + v ⬝ᵥ x := by
              simp [dotProduct, add_mul, Finset.sum_add_distrib]
          _ = 0 := by simp [ihu, ihv]
    | smul a u hu ihu =>
        calc
          (a • u) ⬝ᵥ x = a * (u ⬝ᵥ x) := by
              simp [dotProduct, mul_assoc, Finset.mul_sum]
          _ = 0 := by simp [ihu]
  have hej_mem :
      (Pi.single j (1 : ℝ) : Fin k → ℝ) ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ M i) := by
    rw [hspan]
    simp
  have hej_zero := hdot_zero (Pi.single j (1 : ℝ)) hej_mem
  simpa [dotProduct, Pi.single_apply] using hej_zero

/-- A square system whose rows span the ambient space has at most one
solution. -/
private lemma eq_of_mulVec_eq_of_row_span_eq_top
    {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ}
    {x y : Fin k → ℝ}
    (hspan : Submodule.span ℝ (Set.range fun i : Fin k ↦ M i) = ⊤)
    (hx : M *ᵥ x = M *ᵥ y) :
    x = y := by
  -- Compare the two solutions through the homogeneous equation satisfied by their difference.
  have hsub : M *ᵥ (x - y) = 0 := by
    ext i
    simp [Matrix.mulVec_sub, congrFun hx i]
  have hzero : x - y = 0 :=
    eq_zero_of_mulVec_eq_zero_of_row_span_eq_top hspan hsub
  exact sub_eq_zero.mp hzero

/-- Every extreme point of `{x | A x ≤ b, x ≥ 0}` is integral when `A` is
totally unimodular. -/
lemma extreme_point_mem_integerVectors_of_isTotallyUnimodular
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    {x : Fin n → ℝ}
    (hA : A.IsTotallyUnimodular)
    (hx : x ∈ (nonnegative_matrix_polyhedron A b).extremePoints ℝ) :
    x ∈ integerVectors n := by
  let MZ : Matrix (Fin (m + n)) (Fin n) ℤ := nonnegativeConstraintMatrix A
  let M : Matrix (Fin (m + n)) (Fin n) ℝ := MZ.map (Int.castRingHom ℝ)
  let rhsZ : Fin (m + n) → ℤ := nonnegativeConstraintRhs b
  let rhs : Fin (m + n) → ℝ := fun i ↦ (rhsZ i : ℝ)
  have hx_mem : x ∈ nonnegative_matrix_polyhedron A b := extremePoints_subset hx
  have hx_polyhedron : x ∈ primal_feasible_region M rhs := by
    simpa [M, rhs, MZ, rhsZ, nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b] using hx_mem
  have hx_polyhedron_extreme : x ∈ (primal_feasible_region M rhs).extremePoints ℝ := by

    simpa [M, rhs, MZ, rhsZ, nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b] using hx
  obtain ⟨I, hactive, hlinear⟩ :=
    Matrix.exists_independent_active_rows_of_extremePoint M rhs
      hx_polyhedron hx_polyhedron_extreme
  let BZ : Matrix (Fin n) (Fin n) ℤ := MZ.submatrix I id
  let rhsI : Fin n → ℤ := fun i ↦ rhsZ (I i)
  have hsystem : (BZ.map (Int.castRingHom ℝ)) *ᵥ x = fun i ↦ (rhsI i : ℝ) := by
    -- Restrict the stacked active equalities to the selected independent rows.
    ext i
    simpa [BZ, rhsI, M, rhs, MZ, rhsZ, Matrix.mulVec, dotProduct] using hactive i
  have hlinear_B :
      LinearIndependent ℝ (fun i : Fin n ↦ (BZ.map (Int.castRingHom ℝ)) i) := by
    exact hlinear
  have hspan_B :
      Submodule.span ℝ
          (Set.range fun i : Fin n ↦ (BZ.map (Int.castRingHom ℝ)) i) = ⊤ := by
    -- `n` independent rows in `ℝ^n` already form a basis of the ambient row space.
    simpa using
      hlinear_B.span_eq_top_of_card_eq_finrank'
        (by simp)
  have hTU_B : BZ.IsTotallyUnimodular := by
    exact (nonnegative_constraint_matrix_isTotallyUnimodular hA).submatrix I id
  have hdet_sign : BZ.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    rw [Matrix.isTotallyUnimodular_iff] at hTU_B
    simpa using hTU_B n id id
  have hdet_ne_zero_real : (BZ.map (Int.castRingHom ℝ)).det ≠ 0 := by
    intro hdet_zero
    obtain ⟨r, hr_ne, hr_zero⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff).mpr hdet_zero
    exact hr_ne (eq_zero_of_mulVec_eq_zero_of_row_span_eq_top hspan_B hr_zero)
  have hdet_ne_zero_int : BZ.det ≠ 0 := by
    intro hdet_zero
    apply hdet_ne_zero_real
    rw [show (BZ.map (Int.castRingHom ℝ)).det = (BZ.det : ℝ) by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) BZ).symm]
    exact_mod_cast hdet_zero
  rw [SignType.range_eq (SignType.cast : SignType → ℤ)] at hdet_sign
  rcases hdet_sign with hdet_zero | hdet_neg_one | hdet_one
  · exact (hdet_ne_zero_int hdet_zero).elim
  · refine (mem_integerVectors_iff (n := n) (x := x)).2 ?_
    refine ⟨-BZ.cramer rhsI, ?_⟩
    -- When the determinant is `-1`, negating the Cramer vector recovers the unique solution.
    have hdet_neg_one_real :
        (BZ.map (Int.castRingHom ℝ)).det = (-1 : ℝ) := by
      rw [show (BZ.map (Int.castRingHom ℝ)).det = (BZ.det : ℝ) by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) BZ).symm]
      norm_num [hdet_neg_one]
    have hmul_cramer :
        (BZ.map (Int.castRingHom ℝ)) *ᵥ
            (BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ)) =
          (-1 : ℝ) • (fun i ↦ (rhsI i : ℝ)) := by
      rw [Matrix.mulVec_cramer, hdet_neg_one_real]
    have hneg_solution :
        (BZ.map (Int.castRingHom ℝ)) *ᵥ
            (-(BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ))) =
          fun i ↦ (rhsI i : ℝ) := by
      calc
        (BZ.map (Int.castRingHom ℝ)) *ᵥ
            (-(BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ))) =
            -((BZ.map (Int.castRingHom ℝ)) *ᵥ
              (BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ))) := by
                simpa using Matrix.mulVec_neg
                  ((BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ)))
                  (BZ.map (Int.castRingHom ℝ))
        _ = -((-1 : ℝ) • (fun i ↦ (rhsI i : ℝ))) := by rw [hmul_cramer]
        _ = fun i ↦ (rhsI i : ℝ) := by
              ext i
              simp
    have hcramer_eq :
        -(BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ)) = x := by
      exact eq_of_mulVec_eq_of_row_span_eq_top hspan_B (hneg_solution.trans hsystem.symm)
    calc
      x = -(BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ)) := hcramer_eq.symm
      _ = fun i ↦ ((-BZ.cramer rhsI) i : ℝ) := by
            funext i
            simp only [Pi.neg_apply]
            simpa using congrFun (Matrix.cramer_int_cast BZ rhsI).symm i
  · refine (mem_integerVectors_iff (n := n) (x := x)).2 ?_
    refine ⟨BZ.cramer rhsI, ?_⟩
    -- When the selected determinant is `1`, Cramer's rule gives the unique active solution.
    have hdet_one_eq : BZ.det = 1 := by
      simpa using hdet_one
    have hdet_one_real :
        (BZ.map (Int.castRingHom ℝ)).det = (1 : ℝ) := by
      rw [show (BZ.map (Int.castRingHom ℝ)).det = (BZ.det : ℝ) by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) BZ).symm]
      norm_num [hdet_one_eq]
    have hcramer_system :
        (BZ.map (Int.castRingHom ℝ)) *ᵥ
            (BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ)) =
          fun i ↦ (rhsI i : ℝ) := by
      rw [Matrix.mulVec_cramer, hdet_one_real, one_smul]
    have hcramer_eq :
        (BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ)) = x := by
      exact eq_of_mulVec_eq_of_row_span_eq_top hspan_B (hcramer_system.trans hsystem.symm)
    calc
      x = (BZ.map (Int.castRingHom ℝ)).cramer (fun i ↦ (rhsI i : ℝ)) := hcramer_eq.symm
      _ = fun i ↦ ((BZ.cramer rhsI) i : ℝ) := by
            symm
            exact Matrix.cramer_int_cast BZ rhsI

/-- If `A` is totally unimodular, then every nonnegative polyhedron
`{x | A x ≤ b, x ≥ 0}` is integral. -/
lemma nonnegative_matrix_polyhedron_is_integral_of_isTotallyUnimodular
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (hA : A.IsTotallyUnimodular) :
    is_integral (nonnegative_matrix_polyhedron A b) := by

  refine
    (rational_polyhedron_is_integral_iff_maxima_attained_by_integral_points
      (nonnegative_matrix_polyhedron A b)
      (nonnegative_matrix_polyhedron_is_rational A b)).2 ?_
  intro c z hGreatest
  rcases hGreatest.1 with ⟨x₀, hx₀P, hx₀_obj⟩
  let P : Set (Fin n → ℝ) := nonnegative_matrix_polyhedron A b
  let F : Set (Fin n → ℝ) := face_set P c z
  have hP_polyhedron : is_polyhedron P := nonnegative_matrix_polyhedron_is_polyhedron A b
  have hF_polyhedron : is_polyhedron F := by
    simpa [P, F] using face_set_nonnegative_matrix_polyhedron_is_polyhedron A b c z
  have hvalid : is_valid_inequality P c z := by
    rw [is_valid_inequality_iff]
    intro y hyP
    exact hGreatest.2 ⟨y, hyP, rfl⟩
  have hx₀F : x₀ ∈ F := by
    rw [mem_face_set_iff]
    exact ⟨hx₀P, hx₀_obj⟩
  have hF_nonempty : F.Nonempty := ⟨x₀, hx₀F⟩
  have hF_exposed : IsExposed ℝ P F := by
    simpa [P, F] using isExposed_face_set_of_valid_inequality hvalid
  have hP_lineality : linealitySpace ℝ P = ({0} : Set (Fin n → ℝ)) := by
    ext r
    constructor
    · intro hr
      simp [eq_zero_of_mem_linealitySpace_nonnegative_matrix_polyhedron hr hx₀P]
    · intro hr
      rcases Set.mem_singleton_iff.mp hr with rfl
      exact zero_mem_linealitySpace
  have hF_lineality : linealitySpace ℝ F = ({0} : Set (Fin n → ℝ)) := by
    exact (linealitySpace_eq_of_nonempty_face hP_polyhedron hF_exposed hF_nonempty).trans hP_lineality
  have hF_extreme_nonempty :
      (F.extremePoints ℝ).Nonempty := by
    exact
      (polyhedron_extremePoints_nonempty_iff_linealitySpace_eq_zero
        hF_polyhedron hF_nonempty).2 hF_lineality
  rcases hF_extreme_nonempty with ⟨x, hx_extreme_F⟩
  have hx_extreme_P : x ∈ P.extremePoints ℝ := by
    exact hF_exposed.isExtreme.extremePoints_subset_extremePoints hx_extreme_F
  have hx_int : x ∈ integerVectors n :=
    extreme_point_mem_integerVectors_of_isTotallyUnimodular A b hA hx_extreme_P
  have hxF : x ∈ F := extremePoints_subset hx_extreme_F
  rw [mem_face_set_iff] at hxF
  exact ⟨x, ⟨hxF.1, hx_int⟩, hxF.2⟩

/-- On vectors supported on the selected columns `range g`, the selected
rows `f` of `A *ᵥ y` are exactly the bad minor `A.submatrix f g` applied to the restricted
coordinates. -/
private lemma selectedRows_mulVec_eq_submatrix_mulVec
    {k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (f : Fin k → Fin m)
    (g : Fin k → Fin n)
    (hg : Function.Injective g)
    {y : Fin n → ℝ}
    (hy : ∀ t : Fin n, t ∉ Set.range g → y t = 0) :
    (fun i : Fin k ↦ ((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) =
      ((A.submatrix f g).map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ y (g s)) := by
  ext i
  let gEmb : Fin k ↪ Fin n := ⟨g, hg⟩
  have hfilter :
      Finset.univ.filter (fun t : Fin n ↦ t ∈ Set.range g) = Finset.univ.map gEmb := by
    ext t
    simp [gEmb, Set.mem_range]
  -- Remove the zero columns outside `range g`, then reindex the remaining sum by `g`.
  calc
    ((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i) = ∑ t : Fin n, (A (f i) t : ℝ) * y t := by
      simp [Matrix.mulVec, dotProduct]
    _ = Finset.sum (Finset.univ.filter (fun t : Fin n ↦ t ∈ Set.range g))
          (fun t : Fin n ↦ (A (f i) t : ℝ) * y t) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro t _ ht
      have htg : t ∉ Set.range g := by
        simpa using ht
      simp [hy t htg]
    _ = Finset.sum (Finset.univ.map gEmb) (fun t : Fin n ↦ (A (f i) t : ℝ) * y t) := by
      rw [hfilter]
    _ = ∑ s : Fin k, (A (f i) (g s) : ℝ) * y (g s) := by
      simp [gEmb]
    _ = (((A.submatrix f g).map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ y (g s))) i := by
      simp [Matrix.mulVec, dotProduct]

/-- The `j`th column of the rational inverse solves the `j`th unit
system. -/
private lemma inverseColumn_mulVec_eq_single
    {k : ℕ}
    (C : Matrix (Fin k) (Fin k) ℤ)
    (hdet_ne_zero : C.det ≠ 0)
    (j : Fin k) :
    (C.map (Int.castRingHom ℚ)) *ᵥ (fun i ↦ ((C.map (Int.castRingHom ℚ))⁻¹ i j)) =
      Pi.single j 1 := by
  let Cq : Matrix (Fin k) (Fin k) ℚ := C.map (Int.castRingHom ℚ)
  have hdet_unit : IsUnit Cq.det := by
    rw [show Cq.det = (C.det : ℚ) by
      simpa [Cq] using (RingHom.map_det (Int.castRingHom ℚ) C).symm]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hdet_ne_zero)
  have hmul : Cq * Cq⁻¹ = 1 := Matrix.mul_nonsing_inv Cq hdet_unit
  ext i
  -- Read the matrix identity rowwise as a column equation for the chosen inverse column.
  simpa [Cq, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using
    congrFun (congrFun hmul i) j

/-- A non-totally-unimodular matrix yields an integral right-hand side
whose nonnegative polyhedron has a fractional extreme point. -/
lemma exists_fractional_extreme_point_of_not_isTotallyUnimodular
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ¬ A.IsTotallyUnimodular) :
    ∃ b : Fin m → ℤ, ∃ x : Fin n → ℝ,
      x ∈ (nonnegative_matrix_polyhedron A b).extremePoints ℝ ∧
        x ∉ integerVectors n := by

  rw [Matrix.isTotallyUnimodular_iff] at hA
  push Not at hA
  obtain ⟨k, f, g, hbad⟩ := hA
  let C : Matrix (Fin k) (Fin k) ℤ := A.submatrix f g
  have hC_bad : C.det ∉ Set.range (SignType.cast : SignType → ℤ) := by
    simpa [C] using hbad
  have hC_det_ne_zero : C.det ≠ 0 := by
    intro hzero
    apply hC_bad
    exact ⟨0, by simp [hzero]⟩
  obtain ⟨j, hj⟩ :=
    Matrix.exists_nonintegral_rat_inv_col C hC_det_ne_zero hC_bad
  have hg_injective : Function.Injective g := by
    by_contra hg
    rw [Function.not_injective_iff] at hg
    rcases hg with ⟨i, i', hgi, hii'⟩
    apply hC_det_ne_zero
    apply Matrix.det_zero_of_column_eq hii'
    simp [C, hgi]
  let γQ : Fin k → ℚ := fun i ↦ ((C.map (Int.castRingHom ℚ))⁻¹ i j)
  let γ : Fin k → ℝ := fun i ↦ (γQ i : ℝ)
  let u : Fin k → ℝ := fun i ↦ (⌈γ i⌉ : ℝ) - γ i
  let xbar : Fin n → ℝ := Function.extend g u 0
  let b : Fin m → ℤ := fun r ↦ ⌈(((A.map (Int.castRingHom ℝ)) *ᵥ xbar) r)⌉
  have hxbar_apply_selected : ∀ i : Fin k, xbar (g i) = u i := by
    intro i
    -- On the selected columns, `Function.extend` recovers the defining fractional correction.
    simpa [xbar] using Function.Injective.extend_apply hg_injective u 0 i
  have hxbar_apply_outside : ∀ t : Fin n, t ∉ Set.range g → xbar t = 0 := by
    intro t ht
    -- Outside the selected columns, the witness is forced to vanish.
    simpa [xbar] using Function.extend_apply' (f := g) u 0 t (by
      simpa [Set.mem_range] using ht)
  have hγQ : (C.map (Int.castRingHom ℚ)) *ᵥ γQ = (Pi.single j (1 : ℚ) : Fin k → ℚ) :=
    inverseColumn_mulVec_eq_single C hC_det_ne_zero j
  have hγ : (C.map (Int.castRingHom ℝ)) *ᵥ γ = (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
    -- Cast the rational inverse-column identity to `ℝ`.
    ext i
    have hγi :
        (((C.map (Int.castRingHom ℚ)) *ᵥ γQ) i : ℚ) =
          ((Pi.single j (1 : ℚ) : Fin k → ℚ) i) :=
      congrFun hγQ i
    have hγi_real := congrArg (fun q : ℚ ↦ (q : ℝ)) hγi
    by_cases hij : i = j
    · subst hij
      simpa [γ, γQ, Matrix.mulVec, dotProduct, Pi.single_apply] using hγi_real
    · simpa [γ, γQ, Matrix.mulVec, dotProduct, Pi.single_apply, hij] using hγi_real
  let zceil : Fin k → ℤ := fun i ↦ Int.ceil (γ i)
  have hselected_rows :
      ∀ i : Fin k,
        ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) =
          (((C *ᵥ zceil) i - (Pi.single j (1 : ℤ) : Fin k → ℤ) i : ℤ) : ℝ) := by
    intro i
    have hu :
        u = (fun s : Fin k ↦ (zceil s : ℝ)) - γ := by
      ext s
      simp [u, zceil]
    have hrestrict :=
      congrFun (selectedRows_mulVec_eq_submatrix_mulVec A f g hg_injective hxbar_apply_outside) i
    have hγi : ((C.map (Int.castRingHom ℝ)) *ᵥ γ) i = (Pi.single j (1 : ℝ) : Fin k → ℝ) i := by
      simpa using congrFun hγ i
    -- The chosen rows evaluate to an integral vector `C *ᵥ ⌈γ⌉ - e_j`.
    calc
      ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) =
          (((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ xbar (g s))) i) := hrestrict
      _ = (((C.map (Int.castRingHom ℝ)) *ᵥ u) i) := by
            simp [hxbar_apply_selected]
      _ = (((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ (zceil s : ℝ))) i) -
            (((C.map (Int.castRingHom ℝ)) *ᵥ γ) i) := by
            rw [hu, Matrix.mulVec_sub]
            rfl
      _ = (((C *ᵥ zceil) i : ℝ) - ((Pi.single j (1 : ℝ) : Fin k → ℝ) i)) := by
            rw [hγi]
            simp [zceil, Matrix.mulVec, dotProduct]
      _ = (((C *ᵥ zceil) i - (Pi.single j (1 : ℤ) : Fin k → ℤ) i : ℤ) : ℝ) := by
            by_cases hij : i = j
            · subst hij
              simp
            · simp [hij]
  have hselected_active :
      ∀ i : Fin k, ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) = (b (f i) : ℝ) := by
    intro i
    -- Those chosen rows are integral, so taking ceilings recovers them exactly.
    calc
      ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) =
          (((C *ᵥ zceil) i - (Pi.single j (1 : ℤ) : Fin k → ℤ) i : ℤ) : ℝ) :=
        hselected_rows i
      _ = (b (f i) : ℝ) := by
            have hb_int :
                b (f i) = (C *ᵥ zceil) i - (Pi.single j (1 : ℤ) : Fin k → ℤ) i := by
              dsimp [b]
              simpa using congrArg Int.ceil (hselected_rows i)
            exact_mod_cast hb_int.symm
  have hxbar_mem : xbar ∈ nonnegative_matrix_polyhedron A b := by
    refine ⟨?_, ?_⟩
    · intro r
      -- Feasibility of `A x̄ ≤ b` is immediate from the defining ceiling.
      dsimp [b]
      exact Int.le_ceil (((A.map (Int.castRingHom ℝ)) *ᵥ xbar) r)
    · intro t
      by_cases ht : t ∈ Set.range g
      · rcases ht with ⟨i, rfl⟩
        -- On selected coordinates, `x̄ = ⌈γ⌉ - γ` is nonnegative.
        rw [hxbar_apply_selected]
        exact sub_nonneg.mpr (Int.le_ceil (γ i))
      · -- Off the selected support, the witness is exactly zero.
        rw [hxbar_apply_outside t ht]
        exact le_rfl
  let M : Matrix (Fin (m + n)) (Fin n) ℝ :=
    (nonnegativeConstraintMatrix A).map (Int.castRingHom ℝ)
  let rhs : Fin (m + n) → ℝ := fun i ↦ (nonnegativeConstraintRhs b i : ℝ)
  have hxbar_polyhedron : xbar ∈ primal_feasible_region M rhs := by
    simpa [M, rhs, nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b] using hxbar_mem
  have hxbar_extreme_polyhedron : xbar ∈ (primal_feasible_region M rhs).extremePoints ℝ := by
    refine (mem_extremePoints_iff_left).2 ?_
    refine ⟨hxbar_polyhedron, ?_⟩
    intro y hyP z hzP hseg
    rcases (mem_openSegment_iff_div.mp hseg) with ⟨a, c, ha, hc, hcomb⟩
    have hden_pos : 0 < a + c := by linarith
    have ha_div_pos : 0 < a / (a + c) := by exact div_pos ha hden_pos
    have hc_div_pos : 0 < c / (a + c) := by exact div_pos hc hden_pos
    have hy_mem : y ∈ nonnegative_matrix_polyhedron A b := by
      simpa [M, rhs, nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b] using hyP
    have hz_mem : z ∈ nonnegative_matrix_polyhedron A b := by
      simpa [M, rhs, nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b] using hzP
    have hy_rows : (A.map (Int.castRingHom ℝ)) *ᵥ y ≤ fun r ↦ (b r : ℝ) := hy_mem.1
    have hz_rows : (A.map (Int.castRingHom ℝ)) *ᵥ z ≤ fun r ↦ (b r : ℝ) := hz_mem.1
    have hy_nonneg : 0 ≤ y := hy_mem.2
    have hz_nonneg : 0 ≤ z := hz_mem.2
    have hsupport :
        ∀ t : Fin n, t ∉ Set.range g → y t = 0 ∧ z t = 0 := by
      intro t ht
      have hcoord : (a / (a + c)) * y t + (c / (a + c)) * z t = 0 := by
        have hcoord' := congrFun hcomb t
        rw [hxbar_apply_outside t ht] at hcoord'
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcoord'
      have hy_zero : y t = 0 := by
        have hy_nonpos : y t ≤ 0 := by
          by_contra hy_pos
          have hy_term_pos : 0 < (a / (a + c)) * y t :=
            mul_pos ha_div_pos (lt_of_not_ge hy_pos)
          have hz_term_nonneg : 0 ≤ (c / (a + c)) * z t :=
            mul_nonneg hc_div_pos.le (hz_nonneg t)
          linarith
        exact le_antisymm hy_nonpos (hy_nonneg t)
      have hz_zero : z t = 0 := by
        have hz_nonpos : z t ≤ 0 := by
          by_contra hz_pos
          have hz_term_pos : 0 < (c / (a + c)) * z t :=
            mul_pos hc_div_pos (lt_of_not_ge hz_pos)
          have hy_term_nonneg : 0 ≤ (a / (a + c)) * y t :=
            mul_nonneg ha_div_pos.le (hy_nonneg t)
          linarith
        exact le_antisymm hz_nonpos (hz_nonneg t)
      exact ⟨hy_zero, hz_zero⟩
    have hy_active :
        ∀ i : Fin k, ((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i) = (b (f i) : ℝ) := by
      intro i
      have hrow' := congrArg (fun x : Fin n → ℝ ↦ ((A.map (Int.castRingHom ℝ)) *ᵥ x) (f i)) hcomb
      -- Tightness of the convex combination forces both endpoints to activate the chosen rows.
      have hrow :
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
              (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) =
            (b (f i) : ℝ) := by
        have hrow_eq :
            (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
                (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) =
              ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) := by
          simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using hrow'
        exact hrow_eq.trans (hselected_active i)
      refine le_antisymm (hy_rows (f i)) ?_
      by_contra hlt
      have hlt' : ((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i) < (b (f i) : ℝ) :=
        lt_of_not_ge hlt
      have hy_scaled_lt :
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) <
            (a / (a + c)) * (b (f i) : ℝ) :=
        mul_lt_mul_of_pos_left hlt' ha_div_pos
      have hz_scaled_le :
          (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) ≤
            (c / (a + c)) * (b (f i) : ℝ) :=
        mul_le_mul_of_nonneg_left (hz_rows (f i)) hc_div_pos.le
      have hweights : a / (a + c) + c / (a + c) = (1 : ℝ) := by
        field_simp [hden_pos.ne']
      have hstrict :
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
              (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) <
            (b (f i) : ℝ) := by
        calc
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
              (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) <
              (a / (a + c)) * (b (f i) : ℝ) + (c / (a + c)) * (b (f i) : ℝ) :=
            add_lt_add_of_lt_of_le hy_scaled_lt hz_scaled_le
          _ = ((a / (a + c)) + c / (a + c)) * (b (f i) : ℝ) := by ring
          _ = (b (f i) : ℝ) := by rw [hweights, one_mul]
      have hfalse : (b (f i) : ℝ) < (b (f i) : ℝ) := by
        exact hrow.symm ▸ hstrict
      exact (lt_irrefl _ hfalse)
    have hz_active :
        ∀ i : Fin k, ((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i) = (b (f i) : ℝ) := by
      intro i
      have hrow' := congrArg (fun x : Fin n → ℝ ↦ ((A.map (Int.castRingHom ℝ)) *ᵥ x) (f i)) hcomb
      -- The same tightness argument applies symmetrically to the second endpoint.
      have hrow :
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
              (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) =
            (b (f i) : ℝ) := by
        have hrow_eq :
            (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
                (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) =
              ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) := by
          simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using hrow'
        exact hrow_eq.trans (hselected_active i)
      refine le_antisymm (hz_rows (f i)) ?_
      by_contra hlt
      have hlt' : ((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i) < (b (f i) : ℝ) :=
        lt_of_not_ge hlt
      have hy_scaled_le :
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) ≤
            (a / (a + c)) * (b (f i) : ℝ) :=
        mul_le_mul_of_nonneg_left (hy_rows (f i)) ha_div_pos.le
      have hz_scaled_lt :
          (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) <
            (c / (a + c)) * (b (f i) : ℝ) :=
        mul_lt_mul_of_pos_left hlt' hc_div_pos
      have hweights : a / (a + c) + c / (a + c) = (1 : ℝ) := by
        field_simp [hden_pos.ne']
      have hstrict :
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
              (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) <
            (b (f i) : ℝ) := by
        calc
          (a / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i)) +
              (c / (a + c)) * (((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i)) <
              (a / (a + c)) * (b (f i) : ℝ) + (c / (a + c)) * (b (f i) : ℝ) :=
            add_lt_add_of_le_of_lt hy_scaled_le hz_scaled_lt
          _ = ((a / (a + c)) + c / (a + c)) * (b (f i) : ℝ) := by ring
          _ = (b (f i) : ℝ) := by rw [hweights, one_mul]
      have hfalse : (b (f i) : ℝ) < (b (f i) : ℝ) := by
        exact hrow.symm ▸ hstrict
      exact (lt_irrefl _ hfalse)
    have hy_system :
        ((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ y (g s))) =
          ((C.map (Int.castRingHom ℝ)) *ᵥ u) := by
      ext i
      have hyrestrict :=
        congrFun
          (selectedRows_mulVec_eq_submatrix_mulVec A f g hg_injective
            (fun t ht ↦ (hsupport t ht).1)) i
      have hxrestrict :=
        congrFun (selectedRows_mulVec_eq_submatrix_mulVec A f g hg_injective hxbar_apply_outside) i
      -- Both `y` and `x̄` solve the same selected square subsystem.
      calc
        (((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ y (g s))) i) =
            ((A.map (Int.castRingHom ℝ)) *ᵥ y) (f i) := hyrestrict.symm
        _ = (b (f i) : ℝ) := hy_active i
        _ = ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) := (hselected_active i).symm
        _ = (((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ xbar (g s))) i) := hxrestrict
        _ = (((C.map (Int.castRingHom ℝ)) *ᵥ u) i) := by
              simp [hxbar_apply_selected]
    have hz_system :
        ((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ z (g s))) =
          ((C.map (Int.castRingHom ℝ)) *ᵥ u) := by
      ext i
      have hzrestrict :=
        congrFun
          (selectedRows_mulVec_eq_submatrix_mulVec A f g hg_injective
            (fun t ht ↦ (hsupport t ht).2)) i
      have hxrestrict :=
        congrFun (selectedRows_mulVec_eq_submatrix_mulVec A f g hg_injective hxbar_apply_outside) i
      -- The same selected subsystem forces `z` onto the same restricted solution.
      calc
        (((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ z (g s))) i) =
            ((A.map (Int.castRingHom ℝ)) *ᵥ z) (f i) := hzrestrict.symm
        _ = (b (f i) : ℝ) := hz_active i
        _ = ((A.map (Int.castRingHom ℝ)) *ᵥ xbar) (f i) := (hselected_active i).symm
        _ = (((C.map (Int.castRingHom ℝ)) *ᵥ (fun s : Fin k ↦ xbar (g s))) i) := hxrestrict
        _ = (((C.map (Int.castRingHom ℝ)) *ᵥ u) i) := by
              simp [hxbar_apply_selected]
    have hinj : Function.Injective (C.map (Int.castRingHom ℝ)).mulVec := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr
      rw [Matrix.isUnit_iff_isUnit_det]
      apply isUnit_iff_ne_zero.mpr
      rw [show (C.map (Int.castRingHom ℝ)).det = (C.det : ℝ) by simpa using (RingHom.map_det (Int.castRingHom ℝ) C).symm]
      exact_mod_cast hC_det_ne_zero

    have hy_restricted_eq : (fun s : Fin k ↦ y (g s)) = u :=
      hinj hy_system
    have hz_restricted_eq : (fun s : Fin k ↦ z (g s)) = u :=
      hinj hz_system
    have hy_eq_xbar : y = xbar := by
      ext t
      by_cases ht : t ∈ Set.range g
      · rcases ht with ⟨i, rfl⟩
        simpa [hxbar_apply_selected] using congrFun hy_restricted_eq i
      · rw [(hsupport t ht).1, hxbar_apply_outside t ht]
    have hz_eq_xbar : z = xbar := by
      ext t
      by_cases ht : t ∈ Set.range g
      · rcases ht with ⟨i, rfl⟩
        simpa [hxbar_apply_selected] using congrFun hz_restricted_eq i
      · rw [(hsupport t ht).2, hxbar_apply_outside t ht]
    exact hy_eq_xbar
  have hxbar_extreme : xbar ∈ (nonnegative_matrix_polyhedron A b).extremePoints ℝ := by
    simpa [M, rhs, nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b] using
      hxbar_extreme_polyhedron
  have hxbar_not_integer : xbar ∉ integerVectors n := by
    intro hxint
    rcases (mem_integerVectors_iff (n := n) (x := xbar)).1 hxint with ⟨z, hz⟩
    apply hj
    refine ⟨fun i ↦ Int.ceil (γ i) - z (g i), ?_⟩
    ext i
    have hcoord : xbar (g i) = (z (g i) : ℝ) := congrFun hz (g i)
    -- An integral witness `x̄` would force every inverse-column coordinate to be integral too.
    exact Rat.cast_injective (α := ℝ) <| by
      calc
        ((((fun i ↦ Int.ceil (γ i) - z (g i)) i : ℤ) : ℚ) : ℝ) =
            ((Int.ceil (γ i) - z (g i) : ℤ) : ℝ) := by
              simp
        _ = (⌈γ i⌉ : ℝ) - (z (g i) : ℝ) := by
              simp
        _ = (⌈γ i⌉ : ℝ) - xbar (g i) := by
              rw [← hcoord]
        _ = γ i := by
              rw [hxbar_apply_selected]
              ring
        _ = ((γQ i : ℚ) : ℝ) := rfl
  exact ⟨b, xbar, hxbar_extreme, hxbar_not_integer⟩

/-- Hoffman–Kruskal theorem. Let `A` be an `m × n` integral matrix. Then the polyhedron
`{x | A x ≤ b, x ≥ 0}` is integral for every integral right-hand side `b` if and only if `A` is
totally unimodular. -/
theorem nonnegative_matrix_polyhedron_integral_iff_totally_unimodular
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (∀ b : Fin m → ℤ, is_integral (nonnegative_matrix_polyhedron A b)) ↔
      A.IsTotallyUnimodular := by
  constructor
  · intro hIntegral
    by_contra hA
    rcases exists_fractional_extreme_point_of_not_isTotallyUnimodular A hA with
      ⟨b, x, hx_extreme, hx_frac⟩
    have hx_int :
        x ∈ integerVectors n :=
      ReasLib.Optimization.IntegerProgramming.is_integral.mem_integerVectors_of_mem_extremePoints (hIntegral b) hx_extreme
    exact hx_frac hx_int
  · intro hA b
    exact nonnegative_matrix_polyhedron_is_integral_of_isTotallyUnimodular A b hA

end

/-- With a totally unimodular matrix and integral right-hand side, the nonnegative
polyhedron is the convex hull of its integer points. -/
theorem IntegerHull.hull_eq_of_totallyUnimodular
    {m n : ℕ}
    (A₂ : Matrix (Fin m) (Fin n) ℤ)
    (b₂ : Fin m → ℤ)
    (hA₂ : A₂.IsTotallyUnimodular) :
    IntegerHull.hull (nonnegative_matrix_polyhedron A₂ b₂) =
      nonnegative_matrix_polyhedron A₂ b₂ := by
  have hLattice : integerVectors n = Set.range (fun z : Fin n → ℤ ↦ Int.cast ∘ z) := by
    ext x
    simp only [mem_integerVectors_iff, Set.mem_range]
    exact exists_congr fun _ ↦ eq_comm
  rw [IntegerHull.hull_eq_convexHull, hLattice]
  exact (is_integral_iff.mp
    (nonnegative_matrix_polyhedron_is_integral_of_isTotallyUnimodular A₂ b₂ hA₂)).symm

namespace ReasLib.Optimization.IntegerProgramming

variable {m n : ℕ}

/-- Given the integer set `S := {x ∈ ℤ_+^n : A x ≤ b}`, where `A` is totally
unimodular and `b` may have fractional components, the convex hull of `S` is exactly
`{x ∈ ℝ_+^n : A x ≤ ⌊b⌋}`. -/
theorem convexHull_nonnegativeIntegerFeasibleSet_eq_floor
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (hA : A.IsTotallyUnimodular) :
    convexHull ℝ (nonnegativeIntegerFeasibleSet A b) =
      nonnegative_matrix_polyhedron A (fun i ↦ ⌊b i⌋) := by
  have hIntegral :
      is_integral (nonnegative_matrix_polyhedron A (fun i ↦ ⌊b i⌋)) :=
    nonnegative_matrix_polyhedron_is_integral_of_isTotallyUnimodular A (fun i ↦ ⌊b i⌋) hA
  have hSet :
      nonnegativeIntegerFeasibleSet A b =
        nonnegative_matrix_polyhedron A (fun i ↦ ⌊b i⌋) ∩ integerVectors n := by
    ext x
    rw [mem_nonnegativeIntegerFeasibleSet_iff_floor]
  calc
    convexHull ℝ (nonnegativeIntegerFeasibleSet A b)
        = convexHull ℝ
            (nonnegative_matrix_polyhedron A (fun i ↦ ⌊b i⌋) ∩ integerVectors n) := by
              rw [hSet]
    _ = nonnegative_matrix_polyhedron A (fun i ↦ ⌊b i⌋) := by
          have hLattice : integerVectors n =
              Set.range (fun z : Fin n → ℤ ↦ Int.cast ∘ z) := by
            ext x
            simp only [mem_integerVectors_iff, Set.mem_range]
            exact exists_congr fun _ ↦ eq_comm
          rw [hLattice]
          exact (is_integral_iff.mp hIntegral).symm

end ReasLib.Optimization.IntegerProgramming
