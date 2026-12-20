/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SingularValueConjugate
public import ReasLib.Analysis.FunctionSymmetry.Conjugate
public import ReasLib.Analysis.Convex.Conjugate.Primal
import ReasLib.Analysis.Convex.Conjugate.Coordinate
import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau

/-!
# Convexity of singular-value functions

For a proper extended-real profile invariant under permutations and sign changes, the
lift through the ordered singular values of a real rectangular matrix is lower
semicontinuous and convex exactly when the profile is. Fenchel conjugacy gives the
forward implication. Restricting to rectangular diagonal matrices recovers the profile
and gives the converse. The lift is also proper when the profile is proper.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

public section

open Function Matrix InnerProductSpace
open scoped Matrix Function Matrix.Norms.Frobenius

variable {m n : ℕ}

/-- Evaluating the spectral lift of an absolutely permutation-symmetric function `f` on
the rectangular diagonal of `x` recovers `f x` because its singular values are `|x|↓`. -/
lemma absolutely_symmetric_rectangular_diagonal_pullback_eq
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (x : Fin (min m n) → ℝ) :
    (f ∘ singular_value_function) (Matrix.rectangularDiagonal (m := m) (n := n) x) = f x := by
  -- Replace the diagonal model by its ordered absolute-value singular-value vector.
  rw [Function.comp_apply,
    Matrix.singularValues_rectangularDiagonal_abs]
  -- Absolute permutation symmetry identifies the canonical profile with the original vector.
  exact (hf.map_eq_abs_descendingRearrangement x).symm

/-- The singular-value lift of a closed, convex, absolutely permutation-symmetric profile is
closed and convex. -/
lemma absolutely_symmetric_spectral_closed_convex_forward
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    LowerSemicontinuous (f ∘ singular_value_function) ∧
      is_convex_function (f ∘ singular_value_function) := by
  let fconj : (Fin (min m n) → ℝ) → EReal :=
    fun x ↦ conjugate_function f (dotProductEquiv ℝ (Fin (min m n)) x)
  have hfconj_symm : IsAbsolutelyPermutationSymmetric fconj :=
    conjugate_function.isAbsolutelyPermutationSymmetric f hf hf_convex
  have hmatrix_conj :
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
        conjugate_function (f ∘ singular_value_function) ↑(toDualMap ℝ _ Y)) =
        fconj ∘ singular_value_function := by
    -- The first spectral conjugate formula identifies the matrix conjugate with the vector one.
    simpa [fconj, Function.comp] using! matrix_spectral_conjugate_formula f hf
  have hmatrix_conj_conj :
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
        conjugate_function (fconj ∘ singular_value_function) ↑(toDualMap ℝ _ Y)) =
        (fun x : Fin (min m n) → ℝ ↦
          conjugate_function fconj (dotProductEquiv ℝ (Fin (min m n)) x)) ∘
          singular_value_function := by
    -- Apply the same spectral formula once more to the conjugate profile.
    simpa [Function.comp] using! matrix_spectral_conjugate_formula fconj hfconj_symm
  have hproper : IsProperExtendedRealFunction f := ⟨hf.ne_bot, hf.effective_domain_nonempty⟩
  have hself : biconjugate_function f = f :=
    biconjugate_function_eq_self_of_proper_closed_convex f hproper hf_closed hf_convex
  have hfconj_coordinate : fconj = ERealConvex.fenchelConjugate f :=
    funext fun x ↦ (ERealConvex.fenchelConjugate_eq_conjugate_function f x).symm
  have hbiconjugate :
      (fun x ↦ conjugate_function fconj (dotProductEquiv ℝ (Fin (min m n)) x)) =
        biconjugate_function f := by
    funext x
    rw [← ERealConvex.fenchelConjugate_eq_conjugate_function, hfconj_coordinate,
      ← ERealConvex.fenchelBiconjugate_apply,
      ERealConvex.fenchelBiconjugate_eq_biconjugate_function]
  have hmatrix_self :
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
        conjugate_function (fconj ∘ singular_value_function) ↑(toDualMap ℝ _ Y)) =
        f ∘ singular_value_function := by
    -- The second conjugation turns the vector profile into its biconjugate.
    calc
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
        conjugate_function (fconj ∘ singular_value_function) ↑(toDualMap ℝ _ Y)) =
          (fun x : Fin (min m n) → ℝ ↦
            conjugate_function fconj (dotProductEquiv ℝ (Fin (min m n)) x)) ∘
            singular_value_function := hmatrix_conj_conj
      _ = biconjugate_function f ∘ singular_value_function := by
            rw [hbiconjugate]
      _ = f ∘ singular_value_function := by
            rw [hself]
  let G : Matrix (Fin m) (Fin n) ℝ → EReal :=
    fun Y ↦ conjugate_function (f ∘ singular_value_function) ↑(toDualMap ℝ _ Y)
  have hdouble : conjugate_function_primal G = f ∘ singular_value_function := by
    -- Rewrite the primal conjugate of `G` through the stabilized matrix-side biconjugate route.
    funext Y
    calc
      conjugate_function_primal G Y = conjugate_function G ↑(toDualMap ℝ _ Y) := by
        rw [conjugate_function_primal_apply]
      _ = f (singular_value_function Y) := by
        exact congrFun
          (show (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ conjugate_function G ↑(toDualMap ℝ _ Y)) =
              f ∘ singular_value_function by
            calc
              (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ conjugate_function G ↑(toDualMap ℝ _ Y)) =
                  (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
                    conjugate_function (fconj ∘ singular_value_function) ↑(toDualMap ℝ _ Y)) := by
                      simp [G, hmatrix_conj]
              _ = f ∘ singular_value_function := hmatrix_self) Y
  have hclosedconv := conjugate_function_closed_and_convex G
  -- The conjugate theorem gives closedness and convexity of the double conjugate, which now equals `F`.
  rw [hdouble] at hclosedconv
  exact hclosedconv

/-- If the singular-value lift of an absolutely permutation-symmetric profile is closed and
convex, then the profile is closed and convex by rectangular diagonal pullback. -/
theorem absolutely_symmetric_spectral_closed_convex_reverse
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (hF_closed : LowerSemicontinuous (f ∘ singular_value_function))
    (hF_convex : is_convex_function (f ∘ singular_value_function)) :
    LowerSemicontinuous f ∧ is_convex_function f := by
  have hpull :
      (f ∘ singular_value_function) ∘ (Matrix.rectangularDiagonalLinearMap m n).toAffineMap =
        f := by
    funext x
    exact absolutely_symmetric_rectangular_diagonal_pullback_eq (m := m) (n := n) f hf x
  constructor
  · rw [← hpull]
    exact hF_closed.comp (continuous_rectangularDiagonal (m := m) (n := n))
  · rw [← hpull]
    exact is_convex_function_precompose_affineMap hF_convex
      (Matrix.rectangularDiagonalLinearMap m n).toAffineMap

/-- If `f : ℝ^(min m n) → (-∞, ∞]` is absolutely permutation symmetric and proper,
then its symmetric spectral lift `f ∘ σ` to real `m × n` matrices via the singular-value map
`σ = singular_value_function` is closed and convex if and only if `f` is closed and convex. Here
closedness is expressed by `LowerSemicontinuous` and convexity by `is_convex_function`. -/
theorem absolutely_symmetric_spectral_function_closed_convex_iff
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f) :
    (LowerSemicontinuous (f ∘ singular_value_function) ∧
      is_convex_function (f ∘ singular_value_function)) ↔
        (LowerSemicontinuous f ∧ is_convex_function f) := by
  constructor
  · rintro ⟨hF_closed, hF_convex⟩
    -- The reverse direction is just the diagonal pullback of the matrix-side properties.
    exact absolutely_symmetric_spectral_closed_convex_reverse f hf hF_closed hF_convex
  · rintro ⟨hf_closed, hf_convex⟩
    -- The forward direction is the stabilized conjugate-biconjugate proof skeleton above.
    exact absolutely_symmetric_spectral_closed_convex_forward f hf hf_closed hf_convex

/-- The matrix spectral lift of an absolutely permutation symmetric,
closed, convex profile is proper, closed, and convex on the ambient matrix space. -/
lemma matrixSpectralLift_proper_closed_convex
    (f : (Fin (min m n) → ℝ) → EReal) (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (f ∘ singular_value_function) ∧
      LowerSemicontinuous (f ∘ singular_value_function) ∧
      is_convex_function (f ∘ singular_value_function) := by
  have hproper : IsProperExtendedRealFunction (f ∘ singular_value_function) := by
    refine ⟨?_, ?_⟩
    · intro X
      exact hf_symm.ne_bot (singular_value_function X)
    · rcases hf_symm.effective_domain_nonempty with ⟨x, hx⟩
      refine ⟨Matrix.rectangularDiagonal x, ?_⟩
      have hpull : (f ∘ singular_value_function) (Matrix.rectangularDiagonal x) = f x := by
        simpa only [Function.comp_apply] using
          absolutely_symmetric_rectangular_diagonal_pullback_eq (m := m) (n := n) f hf_symm x
      rw [mem_effective_domain, hpull]
      simpa [mem_effective_domain] using hx
  have hclosedconv :=
    (absolutely_symmetric_spectral_function_closed_convex_iff f hf_symm).2
      ⟨hf_closed, hf_convex⟩
  -- Diagonal evaluation supplies a finite value, and spectral transfer gives closedness
  -- and convexity.
  exact ⟨hproper, hclosedconv.1, hclosedconv.2⟩
