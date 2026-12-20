/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Farkas
public import ReasLib.Analysis.Convex.PolarCone
public import ReasLib.Analysis.Convex.SupportFunction
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polar cones of homogeneous matrix inequalities

For the cone defined by `Ax ≤ 0`, the polar consists of the functionals represented
by `Aᵀ λ` with `λ ≥ 0` under the coordinate dot product. A Farkas implication
characterizes membership in that transpose image. The support function of the
original cone is the extended-real indicator of the polar.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2.
-/

@[expose] public section

universe u

open Matrix
open PointedCone

noncomputable section

section

namespace MatrixCone

variable {m n : ℕ}

/-- The cone cut out by the coordinatewise inequalities `A *ᵥ x ≤ 0`, realized as the preimage of
the positive cone under the matrix linear map. -/
abbrev matrix_nonpositive_cone (A : Matrix (Fin m) (Fin n) ℝ) : PointedCone ℝ (Fin n → ℝ) :=
  (positive ℝ (Fin m → ℝ)).comap (-A).mulVecLin

/-- The Euclidean-dual realization of `transpose_nonnegative_cone A`, transported along
`dotProductEquiv ℝ (Fin n)`. -/
abbrev transpose_nonnegative_dual_cone (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (Module.Dual ℝ (Fin n → ℝ)) :=
  ((transpose_nonnegative_cone A).map (dotProductEquiv ℝ (Fin n)) :
    PointedCone ℝ (Module.Dual ℝ (Fin n → ℝ)))

@[simp]
theorem mem_matrix_nonpositive_cone (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ matrix_nonpositive_cone A ↔ A *ᵥ x ≤ (0 : Fin m → ℝ) := by
  simp [matrix_nonpositive_cone]

@[simp]
theorem mem_transpose_nonnegative_dual_cone
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    y ∈ transpose_nonnegative_dual_cone A ↔
      ∃ z ∈ Set.Ici (0 : Fin m → ℝ), dotProductEquiv ℝ (Fin n) (Aᵀ *ᵥ z) = y := by
  change
    y ∈ ((transpose_nonnegative_cone A).map (dotProductEquiv ℝ (Fin n)) :
      PointedCone ℝ (Module.Dual ℝ (Fin n → ℝ))) ↔
      ∃ z ∈ Set.Ici (0 : Fin m → ℝ), dotProductEquiv ℝ (Fin n) (Aᵀ *ᵥ z) = y
  rw [mem_map]
  constructor
  · rintro ⟨v, hv, hy⟩
    rcases (mem_transpose_nonnegative_cone A v).mp hv with ⟨z, hz, rfl⟩
    exact ⟨z, hz, hy⟩
  · rintro ⟨z, hz, hy⟩
    exact ⟨Aᵀ *ᵥ z, (mem_transpose_nonnegative_cone A _).2 ⟨z, hz, rfl⟩, hy⟩

/-- The coordinate representative of a dual vector evaluates on a vector by the usual dot product. -/
theorem dotProduct_dotProductEquiv_symm_apply
    (y : Module.Dual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x = y x := by
  -- Evaluate the identity `dotProductEquiv.symm_apply_apply` at the point `x`.
  have hpair :
      (dotProductEquiv ℝ (Fin n) ((dotProductEquiv ℝ (Fin n)).symm y)) x = y x := by
    exact congrArg (fun f : Module.Dual ℝ (Fin n → ℝ) => f x)
      ((dotProductEquiv ℝ (Fin n)).apply_symm_apply y)
  -- Unfold `dotProductEquiv` once to expose the coordinate pairing.
  simpa [dotProductEquiv] using hpair

/-- Membership in the polar cone of the matrix inequality cone is equivalent to the
corresponding coordinatewise Farkas implication. -/
theorem mem_polar_cone_matrix_nonpositive_cone_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    y ∈ (matrix_nonpositive_cone A).polarCone ↔
      ∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) →
        dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x ≤ 0 := by
  constructor
  · intro hy x hx
    -- Convert polar membership into a bound on the pairing with every feasible `x`.
    have hy' : y ∈ polar_cone (matrix_nonpositive_cone A : Set (Fin n → ℝ)) :=
      (PointedCone.mem_polarCone _ _).mp hy
    have hyx : y x ≤ 0 :=
      (mem_polar_cone _ _).mp hy' x ((mem_matrix_nonpositive_cone A x).2 hx)
    -- Rewrite the dual evaluation in coordinates through `dotProductEquiv`.
    simpa [dotProduct_dotProductEquiv_symm_apply] using hyx
  · intro hy
    apply (PointedCone.mem_polarCone _ _).2
    rw [mem_polar_cone]
    intro x hx
    -- Turn set membership back into the matrix inequality hypothesis expected by Farkas.
    have hyx :
        dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x ≤ 0 :=
      hy x ((mem_matrix_nonpositive_cone A x).1 hx)
    -- Transport the coordinate pairing back to the dual evaluation.
    simpa [dotProduct_dotProductEquiv_symm_apply] using hyx

/-- The coordinate Farkas implication is equivalent to membership in the transported
transpose nonnegative dual cone. -/
theorem farkasImplication_iff_memTransposeNonnegativeDualCone
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) →
        dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x ≤ 0) ↔
      y ∈ transpose_nonnegative_dual_cone A := by
  constructor
  · intro hy
    -- Farkas gives a nonnegative multiplier whose transpose image represents `y`.
    rcases (farkas_lemma_second_formulation ((dotProductEquiv ℝ (Fin n)).symm y) A).mp hy with
      ⟨z, hz, hzEq⟩
    rw [mem_transpose_nonnegative_dual_cone]
    refine ⟨z, hz, ?_⟩
    -- Apply `dotProductEquiv` to move the certificate into the dual space.
    simpa using congrArg (dotProductEquiv ℝ (Fin n)) hzEq
  · intro hy
    rw [mem_transpose_nonnegative_dual_cone] at hy
    rcases hy with ⟨z, hz, hzEq⟩
    -- Pull the dual certificate back to coordinates before invoking Farkas.
    have hzEq' : Aᵀ *ᵥ z = (dotProductEquiv ℝ (Fin n)).symm y := by
      simpa using congrArg ((dotProductEquiv ℝ (Fin n)).symm) hzEq
    exact
      (farkas_lemma_second_formulation ((dotProductEquiv ℝ (Fin n)).symm y) A).mpr
        ⟨z, hz, hzEq'⟩

/-- The polar cone of the matrix inequality set consists exactly of Euclidean-dual vectors of the
form `Aᵀ *ᵥ λ` with `λ ≥ 0`. -/
theorem polar_cone_matrix_nonpositive_cone_eq_transpose_nonnegative_dual_cone
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (matrix_nonpositive_cone A).polarCone = transpose_nonnegative_dual_cone A := by
  -- Route correction: keep the proof at the set-membership/API level and only transport through
  -- `dotProductEquiv` once, instead of unfolding the pointed-cone constructions in the main goal.
  ext y
  change y ∈ (matrix_nonpositive_cone A).polarCone ↔ y ∈ transpose_nonnegative_dual_cone A
  -- Chain the polar-cone normalization with the Farkas membership bridge.
  rw [mem_polar_cone_matrix_nonpositive_cone_iff]
  rw [farkasImplication_iff_memTransposeNonnegativeDualCone]

/-- The support function of the matrix inequality cone is the indicator function
of its transported transpose nonnegative dual cone. -/
theorem support_function_eq_indicator_transpose_nonnegative_dual_cone
    (A : Matrix (Fin m) (Fin n) ℝ) :
    SupportFunction.support_function (matrix_nonpositive_cone A) = δ_(transpose_nonnegative_dual_cone A) :=
    by
  -- Then apply the cone support-function identity and rewrite the polar cone explicitly.
  calc
    SupportFunction.support_function (matrix_nonpositive_cone A)
        = δ_((matrix_nonpositive_cone A).polarCone) :=
          by
            simpa using
              PointedCone.support_function_eq_indicatorFunction_polarCone
                (matrix_nonpositive_cone A)
    _ = δ_(transpose_nonnegative_dual_cone A) := by
          congr 1
          simpa using
            polar_cone_matrix_nonpositive_cone_eq_transpose_nonnegative_dual_cone A

end MatrixCone
end

/-! Compatibility declarations preserving the original source-facing API. -/

/-- The matrix inequality cone, exposed at the original root API name. -/
abbrev matrix_nonpositive_cone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    PointedCone ℝ (Fin n → ℝ) := MatrixCone.matrix_nonpositive_cone A

/-- The transported transpose certificate cone at the original root API name. -/
abbrev transpose_nonnegative_dual_cone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (Module.Dual ℝ (Fin n → ℝ)) := MatrixCone.transpose_nonnegative_dual_cone A

/-- Membership in the matrix inequality cone is the defining coordinatewise bound. -/
theorem mem_matrix_nonpositive_cone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ∈ matrix_nonpositive_cone A ↔ A *ᵥ x ≤ (0 : Fin m → ℝ) := by
  simpa only [matrix_nonpositive_cone] using MatrixCone.mem_matrix_nonpositive_cone A x

/-- Membership in the transported transpose cone has a nonnegative multiplier witness. -/
theorem mem_transpose_nonnegative_dual_cone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Module.Dual ℝ (Fin n → ℝ)) :
    y ∈ transpose_nonnegative_dual_cone A ↔
      ∃ z ∈ Set.Ici (0 : Fin m → ℝ), dotProductEquiv ℝ (Fin n) (Aᵀ *ᵥ z) = y := by
  simpa only [transpose_nonnegative_dual_cone] using
    MatrixCone.mem_transpose_nonnegative_dual_cone A y

/-- Dual evaluation agrees with the dot product of its coordinate representative. -/
theorem dotProduct_dotProductEquiv_symm_apply {n : ℕ} (y : Module.Dual ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x = y x := by
  exact MatrixCone.dotProduct_dotProductEquiv_symm_apply y x

/-- Polar membership is equivalent to the matrix inequality implication. -/
theorem mem_polar_cone_matrix_nonpositive_cone_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    y ∈ (matrix_nonpositive_cone A).polarCone ↔
      ∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) →
        dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x ≤ 0 := by
  simpa only [matrix_nonpositive_cone] using
    MatrixCone.mem_polar_cone_matrix_nonpositive_cone_iff A y

/-- The coordinate Farkas implication characterizes transported dual-cone membership. -/
theorem farkasImplication_iff_memTransposeNonnegativeDualCone {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) →
        dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x ≤ 0) ↔
      y ∈ transpose_nonnegative_dual_cone A := by
  simpa only [transpose_nonnegative_dual_cone] using
    MatrixCone.farkasImplication_iff_memTransposeNonnegativeDualCone A y

/-- The polar of the matrix inequality cone is its transported transpose certificate cone. -/
theorem polar_cone_matrix_nonpositive_cone_eq_transpose_nonnegative_dual_cone {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (matrix_nonpositive_cone A).polarCone = transpose_nonnegative_dual_cone A := by
  simpa only [matrix_nonpositive_cone, transpose_nonnegative_dual_cone] using
    MatrixCone.polar_cone_matrix_nonpositive_cone_eq_transpose_nonnegative_dual_cone A

/-- The support function of the matrix inequality cone is the indicator of its polar. -/
theorem support_function_eq_indicator_polar_cone {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    SupportFunction.support_function (matrix_nonpositive_cone A) =
      δ_(transpose_nonnegative_dual_cone A) := by
  simpa only [matrix_nonpositive_cone, transpose_nonnegative_dual_cone] using
    MatrixCone.support_function_eq_indicator_transpose_nonnegative_dual_cone A
