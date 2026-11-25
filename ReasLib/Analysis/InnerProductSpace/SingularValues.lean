module

public import ReasLib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.Normed.Operator.MinimalSingularValue
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import ReasLib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-- The operator norm of a linear map between finite-dimensional real inner product spaces
is its first singular value. -/
theorem LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  by_cases hk : 0 < Module.finrank ℝ E
  · let k : ℕ := Module.finrank ℝ E
    have hn : Module.finrank ℝ E = k := rfl
    have hgram :=
      (LinearMap.isPositive_adjoint_comp_self T).norm_eq_eigenvalues_zero hn hk
    have hnorm_sq : ‖T.toContinuousLinearMap‖ ^ 2 =
        (LinearMap.isPositive_adjoint_comp_self T).isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
      -- Compare `‖T‖²` with the top Gram eigenvalue.
      calc
        ‖T.toContinuousLinearMap‖ ^ 2 = ‖(LinearMap.adjoint T ∘ₗ T).toContinuousLinearMap‖ := by
          simpa [pow_two] using!
            (ContinuousLinearMap.norm_adjoint_comp_self T.toContinuousLinearMap).symm
        _ = (LinearMap.isPositive_adjoint_comp_self T).isSymmetric.eigenvalues hn ⟨0, hk⟩ := hgram
    have hsq : ‖T.toContinuousLinearMap‖ ^ 2 = T.singularValues 0 ^ 2 := by
      -- The squared singular values are the ordered eigenvalues of `T†T`.
      exact hnorm_sq.trans (LinearMap.sq_singularValues_fin T hn ⟨0, hk⟩).symm
    have hnorm_nonneg : 0 ≤ ‖T.toContinuousLinearMap‖ := norm_nonneg _
    have hσ_nonneg : 0 ≤ T.singularValues 0 := T.singularValues_nonneg 0
    -- Both sides are nonnegative, so the square equality upgrades to equality.
    exact le_antisymm
      (by nlinarith [hsq])
      (by nlinarith [hsq])
  · have hfinrank : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hk
    have hzero : ∀ x : E, x = 0 := finrank_zero_iff_forall_zero.mp hfinrank
    have hT : T = 0 := by
      -- A linear map out of the zero-dimensional space is zero.
      ext x
      simp [hzero x]
    rw [hT]
    simp

open scoped InnerProduct

universe u v w

/-- Let `A` be a continuous linear map between complete finite-dimensional inner product
spaces. If its adjoint has positive least singular value, every right-hand side `b` has a
preimage with norm at most `‖b‖ / (A†).minimalSingularValue`. -/
theorem ContinuousLinearMap.exists_preimage_norm_le_of_adjoint_minimalSingularValue_pos
    {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] [FiniteDimensional 𝕜 E₂]
    (A : E₁ →L[𝕜] E₂) (hA : 0 < (A†).minimalSingularValue) (b : E₂) :
    ∃ x : E₁, A x = b ∧ ‖x‖ ≤ ‖b‖ / (A†).minimalSingularValue := by
  obtain ⟨x, _, hx, hnorm⟩ :=
    A.exists_preimage_norm_le_of_adjoint_lower_bound hA (A†).minimalSingularValue_mul_norm_le b
  exact ⟨x, hx, hnorm⟩
