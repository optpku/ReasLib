/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SingularValues
public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.PNat.Defs

/-!
# Schatten norms and spectral ℓᵖ norms

The Schatten `p`-norm of a real matrix is the ℓᵖ norm of its singular-value
vector. For `p = 1` it is the sum of the singular values, for `p = 2` it is
the square root of the trace of `Xᵀ * X`, and for `p = ∞` it is the
Euclidean operator norm.

For real symmetric matrices the module also defines the ℓᵖ norm of the
eigenvalue vector. For positive integer `p` it expresses half the square of
that norm in terms of the trace of a power of the matrix absolute value.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
-/

@[expose] public section

open Matrix WithLp
open scoped BigOperators Matrix RealSymmetricMatrixSpace

noncomputable section

variable {m n : ℕ}

/-- The Schatten `p`-norm of a real `m × n` matrix is the `ℓ^p` norm of its
finite singular-value vector. -/
noncomputable def matrix_schatten_norm (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖

notation "S_[" p "]" => matrix_schatten_norm p

/-- The defining formula for the matrix Schatten `p`-norm is the `WithLp p` norm of the singular
value vector. -/
@[simp] theorem matrix_schatten_norm_def (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    matrix_schatten_norm p X =
      ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖ := by
  rfl

/-- The matrix Schatten `p`-norm is nonnegative. -/
theorem matrix_schatten_norm_nonneg (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrix_schatten_norm p X := by
  rw [matrix_schatten_norm_def]
  exact norm_nonneg _

/-- The Schatten `1`-norm of a real matrix is the sum of its finite singular values. -/
theorem matrix_schatten_one_norm_eq_sum_singular_values
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(1 : ENNReal)] X =
      ∑ i : Fin (min m n), X.toEuclideanLin.singularValues i := by
  rw [matrix_schatten_norm_def, PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Real.norm_eq_abs, abs_of_nonneg]
  exact X.toEuclideanLin.singularValues_nonneg i

/-- The Schatten `∞`-norm of a real matrix is its largest singular value. -/
theorem matrix_schatten_top_norm_eq_first_singular_value
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = X.toEuclideanLin.singularValues 0 := by
  by_cases hk : 0 < min m n
  · -- In the nonempty case, the ordered singular-value vector is antitone and nonnegative, so its
    rw [matrix_schatten_norm_def]
    simpa using linfty_norm_eq_first_of_antitone_nonneg hk
      (fun i j hij ↦
        X.toEuclideanLin.singularValues_antitone (show (i : ℕ) ≤ j from hij))
      (fun i ↦ X.toEuclideanLin.singularValues_nonneg i)
  · -- If `min m n = 0`, then one side of the matrix is empty, so the matrix and all its singular
    have hmin : min m n = 0 := Nat.eq_zero_of_not_pos hk
    have hm_or_hn : m = 0 ∨ n = 0 := by
      omega
    rcases hm_or_hn with hm | hn
    · subst hm
      have hX : X = 0 := Subsingleton.elim _ _
      have hfun : (fun i : Fin (min 0 n) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        ext i
        exact Fin.elim0 i
      have htoLp :
          toLp (⊤ : ENNReal) (fun i : Fin (min 0 n) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        rw [WithLp.toLp_eq_zero]
        exact hfun
      have hσ : X.toEuclideanLin.singularValues 0 = 0 := by
        simp [hX]
      rw [matrix_schatten_norm_def, htoLp, hσ]
      simp
    · subst hn
      have hX : X = 0 := Subsingleton.elim _ _
      have hfun : (fun i : Fin (min m 0) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        rw [Nat.min_eq_right (Nat.zero_le m)]
        ext i
        exact Fin.elim0 i
      have htoLp :
          toLp (⊤ : ENNReal) (fun i : Fin (min m 0) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        rw [WithLp.toLp_eq_zero]
        exact hfun
      have hσ : X.toEuclideanLin.singularValues 0 = 0 := by
        simp [hX]
      rw [matrix_schatten_norm_def, htoLp, hσ]
      simp

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- The Schatten `∞`-norm of a real matrix equals the Euclidean induced matrix operator norm. -/
theorem matrix_schatten_top_norm_eq_l2_induced_matrix_norm
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = ‖X‖ := by
  calc
    S_[⊤] X = X.toEuclideanLin.singularValues 0 := by
      exact matrix_schatten_top_norm_eq_first_singular_value X
    _ = ‖X‖ := by
      exact (Matrix.l2_induced_matrix_norm_eq_max_singular_value X).symm

end L2Operator

/-- The Schatten `2`-norm of a real matrix is the Euclidean norm of its singular-value vector. -/
theorem matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) := by
  simp [matrix_schatten_norm_def, PiLp.norm_eq_of_L2]

/-- The Schatten `2`-norm of a real matrix equals `√(Tr(Xᵀ X))`. -/
theorem matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (Matrix.trace (Xᵀ * X)) := by
  rw [matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values]
  rw [sum_sq_singular_values_eq_trace_transpose_mul]

namespace RealSymmetricMatrixSpace

open scoped MatrixOrder

/-- For an exponent `1 ≤ p ≤ ∞`, the spectral `p`-norm of a real symmetric matrix is the
`ℓ_p` norm of its Hermitian eigenvalue vector, with eigenvalues counted with multiplicity. -/
def spectralPNorm (p : Set.Ici (1 : ENNReal))
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  ‖WithLp.toLp (p : ENNReal) (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues‖

/-- The spectral `p`-norm is computed as the `WithLp` norm of the Hermitian eigenvalue vector. -/
theorem spectralPNorm_eq_eigenvalueNorm (p : Set.Ici (1 : ENNReal))
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    spectralPNorm p X =
      ‖WithLp.toLp (p : ENNReal) (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues‖ :=
  rfl

/-- The `ℓ_p` norms of the eigenvalue vectors of a real symmetric matrix and its absolute
value coincide. -/
private theorem absEigenvalueLpNormEqOriginal (p : Set.Ici (1 : ENNReal))
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ‖WithLp.toLp (p : ENNReal)
        (mem_iff_isSymm.mp (abs X).property).isHermitian_of_real.eigenvalues‖ =
      ‖WithLp.toLp (p : ENNReal) (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues‖ := by
  let hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  let hAbs := (mem_iff_isSymm.mp (abs X).property).isHermitian_of_real
  change ‖WithLp.toLp (p : ENNReal) hAbs.eigenvalues‖ =
    ‖WithLp.toLp (p : ENNReal) hX.eigenvalues‖
  have hNonneg : ∀ i, 0 ≤ hAbs.eigenvalues i := fun i =>
    (Matrix.nonneg_iff_posSemidef.mp (abs_nonneg X)).eigenvalues_nonneg i
  have hNorm : ∀ i, ‖hAbs.eigenvalues i‖ = hAbs.eigenvalues i := fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg i)]
  by_cases hpTop : (p : ENNReal) = ⊤
  · -- The supremum norm depends only on the range, including in dimension zero.
    have hRange :
        Set.range (fun i => ‖hAbs.eigenvalues i‖) = Set.range (fun i => ‖hX.eigenvalues i‖) := by
      calc
        Set.range (fun i => ‖hAbs.eigenvalues i‖) = Set.range hAbs.eigenvalues :=
          congrArg Set.range (funext hNorm)
        _ = spectrum ℝ ((abs X : Matrix (Fin n) (Fin n) ℝ)) :=
          hAbs.spectrum_real_eq_range_eigenvalues.symm
        _ = (fun z : ℝ => ‖z‖) '' spectrum ℝ X.val := by
          rw [coe_abs]
          exact CFC.spectrum_abs X.val hX.isSelfAdjoint
        _ = Set.range (fun i => ‖hX.eigenvalues i‖) := by
          rw [hX.spectrum_real_eq_range_eigenvalues]
          exact (Set.range_comp' (fun z : ℝ => ‖z‖) hX.eigenvalues).symm
    rw [hpTop, PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    change sSup (Set.range (fun i => ‖hAbs.eigenvalues i‖)) =
      sSup (Set.range (fun i => ‖hX.eigenvalues i‖))
    rw [hRange]
  · -- For finite p, the trace comparison counts each eigenvalue with its multiplicity.
    have hpPos : 0 < (p : ENNReal).toReal :=
      ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le p.property)) hpTop
    let f : ℝ → ℝ := fun x => x ^ (p : ENNReal).toReal
    have hContinuous : Continuous f :=
      Real.continuous_rpow_const hpPos.le
    have hSum : ∑ i, f ‖hAbs.eigenvalues i‖ = ∑ i, f ‖hX.eigenvalues i‖ := calc
      ∑ i, f ‖hAbs.eigenvalues i‖ = ∑ i, f (hAbs.eigenvalues i) := by
        simp only [hNorm]
      _ = (hAbs.cfc f).trace := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          (hAbs.trace_cfc_eq_sum_map_eigenvalues f).symm
      _ = (cfc (fun x : ℝ => f ‖x‖) X.val).trace := by
        rw [← hAbs.cfc_eq, coe_abs]
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          congrArg Matrix.trace
            (cfc_comp_norm f X.val hX.isSelfAdjoint hContinuous.continuousOn).symm
      _ = (hX.cfc (fun x : ℝ => f ‖x‖)).trace := by
        rw [hX.cfc_eq]
      _ = ∑ i, f ‖hX.eigenvalues i‖ := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          hX.trace_cfc_eq_sum_map_eigenvalues (fun x : ℝ => f ‖x‖)
    rw [PiLp.norm_eq_sum hpPos, PiLp.norm_eq_sum hpPos]
    change (∑ i, f ‖hAbs.eigenvalues i‖) ^ (1 / (p : ENNReal).toReal) =
      (∑ i, f ‖hX.eigenvalues i‖) ^ (1 / (p : ENNReal).toReal)
    rw [hSum]

/-- For every exponent `1 ≤ p ≤ ∞`, the spectral `p`-norm can also be computed from the
eigenvalue vector of the symmetric absolute value. -/
theorem spectralPNorm_eq_abs_eigenvalueNorm (p : Set.Ici (1 : ENNReal))
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    spectralPNorm p X =
      ‖WithLp.toLp (p : ENNReal)
        (mem_iff_isSymm.mp (abs X).property).isHermitian_of_real.eigenvalues‖ := by
  rw [spectralPNorm_eq_eigenvalueNorm]
  exact (absEigenvalueLpNormEqOriginal p X).symm

end RealSymmetricMatrixSpace

/-- For a positive integer `p`, the smoothing functional on real symmetric matrices is
half the squared `ℓ_{2p}` norm of the eigenvalue vector. It is defined as half the
`1/p` power of the trace of the `2p`-th matrix power. -/
def squaredLpMatrixNormSmoothing (p : ℕ+)
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  (1 / 2 : ℝ) * Real.rpow (π[2 * (p : ℕ)] X) (1 / (p : ℝ))

/-- The smoothing functional at a positive integer `p` is half the `1/p` power of
the trace of `X ^ (2p)`. -/
theorem squaredLpMatrixNormSmoothing_eq_half_rpow_powerTrace (p : ℕ+)
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    squaredLpMatrixNormSmoothing p X =
      (1 / 2 : ℝ) * Real.rpow (π[2 * (p : ℕ)] X) (1 / (p : ℝ)) :=
  rfl

namespace RealSymmetricMatrixSpace

/-- For each positive integer `p`, the smoothing functional of a real symmetric matrix
is half the square of its spectral `2p`-norm. -/
theorem squaredLpMatrixNormSmoothing_eq_half_sq_spectralPNorm (p : ℕ+)
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    squaredLpMatrixNormSmoothing p X =
      (1 / 2 : ℝ) *
        spectralPNorm ⟨((2 * (p : ℕ) : ℕ) : ENNReal), by
          change 1 ≤ ((2 * (p : ℕ) : ℕ) : ENNReal)
          have hp := p.pos
          exact_mod_cast (show 1 ≤ 2 * (p : ℕ) by omega)⟩ X ^ (2 : ℕ) := by
  let k : ℕ := 2 * (p : ℕ)
  have hk : 1 ≤ (k : ENNReal) := by
    have hp := p.pos
    exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
  let hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  change squaredLpMatrixNormSmoothing p X =
    (1 / 2 : ℝ) * spectralPNorm ⟨(k : ENNReal), hk⟩ X ^ (2 : ℕ)
  have hNorm : spectralPNorm ⟨(k : ENNReal), hk⟩ X =
      (∑ i, ‖hX.eigenvalues i‖ ^ k) ^ (1 / (k : ℝ)) := by
    rw [spectralPNorm_eq_eigenvalueNorm]
    exact @PiLp.norm_eq_of_nat (Fin n) _ (k : ENNReal) ⟨hk⟩ (fun _ => ℝ) _ k rfl
      (WithLp.toLp (k : ENNReal) hX.eigenvalues)
  have hTrace : (∑ i, ‖hX.eigenvalues i‖ ^ k) = π[k] X := by
    calc
      ∑ i, ‖hX.eigenvalues i‖ ^ k = ∑ i, hX.eigenvalues i ^ k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
      _ = (hX.cfc (fun x : ℝ => x ^ k)).trace := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          (hX.trace_cfc_eq_sum_map_eigenvalues (fun x : ℝ => x ^ k)).symm
      _ = π[k] X := by
        rw [← hX.cfc_eq, cfc_pow_id X.val k hX.isSelfAdjoint, powerTrace_def]
  have hNonneg : 0 ≤ π[k] X := by
    rw [← hTrace]
    exact Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
  have hExponent : (1 / (k : ℝ)) * (2 : ℕ) = 1 / (p : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.pos
    simp only [k, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hp.ne']
  rw [hNorm, hTrace, ← Real.rpow_mul_natCast hNonneg, hExponent]
  rfl

end RealSymmetricMatrixSpace

end

end
