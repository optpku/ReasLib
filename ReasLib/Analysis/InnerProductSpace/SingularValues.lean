/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Integration reference: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, ReasBook, Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import ReasLib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.Normed.Operator.MinimalSingularValue
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import ReasLib.Analysis.InnerProductSpace.Adjoint

/-!
# Singular quotients, operator norms, and preimage bounds

For a linear map between finite-dimensional real inner product spaces, the
operator norm is its largest singular value. This follows by comparing the
squared norm with the top eigenvalue of the adjoint composed with the map.

For a continuous linear map between finite-dimensional real or complex inner
product spaces, positivity of the adjoint’s least singular value gives a
preimage of every right-hand side. Its norm is bounded by the norm of the
right-hand side divided by that least singular value.

The spectrum of a positive real endomorphism consists of the singular values
indexed below the dimension.

For algebraic linear maps the module also defines the singular quotient and its
infimum and supremum on the nonzero vectors of a subspace.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 1.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 4.
-/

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

/-- The real spectrum of a positive endomorphism of a finite-dimensional real inner product
space is the set of its singular values at indices strictly below the dimension. -/
theorem LinearMap.spectrum_eq_range_singularValues_of_isPositive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsPositive) :
    spectrum ℝ T = Set.range (fun i : Fin (Module.finrank ℝ E) ↦ T.singularValues i) := by
  have hsq : T.adjoint ∘ₗ T = T ^ 2 := by
    rw [hT.adjoint_eq, pow_two]
    rfl
  ext μ
  constructor
  · intro hμ
    have heigen := Module.End.HasEigenvalue.of_mem_spectrum hμ
    obtain ⟨j, hj⟩ := hT.isSymmetric.exists_eigenvalues_eq rfl heigen
    change hT.isSymmetric.eigenvalues rfl j = μ at hj
    have hμ_nonneg : 0 ≤ μ := by
      simpa only [hj] using hT.nonneg_eigenvalues rfl j
    have heigen_sq : Module.End.HasEigenvalue (T.adjoint ∘ₗ T) (μ ^ 2) := by
      rw [hsq]
      exact heigen.pow 2
    obtain ⟨i, hi⟩ := T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq rfl heigen_sq
    refine ⟨i, (sq_eq_sq₀ (T.singularValues_nonneg i) hμ_nonneg).1 ?_⟩
    exact (T.sq_singularValues_fin rfl i).trans hi
  · rintro ⟨i, rfl⟩
    obtain ⟨v, hv⟩ :=
      (T.hasEigenvalue_adjoint_comp_self_sq_singularValues i.isLt).exists_hasEigenvector
    let b := hT.isSymmetric.eigenvectorBasis rfl
    have hv_repr : b.repr v ≠ 0 := by
      exact fun h ↦ hv.2 (b.repr.injective (by simpa using h))
    have hv_coord : ∃ j, b.repr v j ≠ 0 := by
      by_contra! h
      exact hv_repr (by ext j; exact h j)
    obtain ⟨j, hj⟩ := hv_coord
    have hcoord := congrArg (fun w ↦ b.repr w j) hv.apply_eq_smul
    have hsq_coord :
        (hT.isSymmetric.eigenvalues rfl j) ^ 2 * b.repr v j =
          (T.singularValues i) ^ 2 * b.repr v j := by
      simpa only [hsq, pow_two, Module.End.mul_apply, LinearIsometryEquiv.map_smul,
        PiLp.smul_apply, smul_eq_mul, b, hT.isSymmetric.eigenvectorBasis_apply_self_apply,
        mul_assoc] using! hcoord
    have heq : hT.isSymmetric.eigenvalues rfl j = T.singularValues i :=
      (sq_eq_sq₀ (hT.nonneg_eigenvalues rfl j) (T.singularValues_nonneg i)).1
        (mul_right_cancel₀ hj hsq_coord)
    change T.singularValues (i : ℕ) ∈ spectrum ℝ T
    rw [← heq]
    exact (hT.isSymmetric.hasEigenvalue_eigenvalues rfl j).mem_spectrum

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

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The singular-value quotient `‖Tx‖ / ‖x‖`. -/
noncomputable def singularQuotient (T : E →ₗ[𝕜] F) (x : E) : ℝ :=
  ‖T x‖ / ‖x‖

/-- The singular quotient is unchanged under nonzero scalar multiplication. -/
theorem singularQuotient_smul [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (x : E) {c : 𝕜} (hc : c ≠ 0) :
    singularQuotient T (c • x) = singularQuotient T x := by
  unfold singularQuotient
  rw [map_smul, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- The infimum of the singular quotient over the nonzero vectors of a subspace. -/
noncomputable def minSingularQuotientOn (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) : ℝ :=
  ⨅ x : { x : U // (x : E) ≠ 0 }, singularQuotient T x

/-- The supremum of the singular quotient over the nonzero vectors of a subspace. -/
noncomputable def maxSingularQuotientOn (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) : ℝ :=
  ⨆ x : { x : U // (x : E) ≠ 0 }, singularQuotient T x

/-- Singular quotients of a finite-dimensional linear map are bounded above. -/
theorem bddAbove_range_singularQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) :
    BddAbove (Set.range fun x : { x : E // x ≠ 0 } => singularQuotient T x) := by
  refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold singularQuotient
  have hx : 0 < ‖(x : E)‖ := norm_pos_iff.mpr x.property
  exact (div_le_iff₀ hx).mpr (T.toContinuousLinearMap.le_opNorm (x : E))

/-- Singular quotients of a finite-dimensional linear map are bounded below. -/
theorem bddBelow_range_singularQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) :
    BddBelow (Set.range fun x : { x : E // x ≠ 0 } => singularQuotient T x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold singularQuotient
  positivity

/-- Singular quotients restricted to a subspace are bounded above. -/
theorem bddAbove_range_singularQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : { x : U // (x : E) ≠ 0 } => singularQuotient T x) := by
  obtain ⟨C, hC⟩ := bddAbove_range_singularQuotient T
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC ⟨⟨(x : E), x.property⟩, rfl⟩

/-- Singular quotients restricted to a subspace are bounded below. -/
theorem bddBelow_range_singularQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    BddBelow (Set.range fun x : { x : U // (x : E) ≠ 0 } => singularQuotient T x) := by
  obtain ⟨C, hC⟩ := bddBelow_range_singularQuotient T
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC ⟨⟨(x : E), x.property⟩, rfl⟩

/-- The restricted singular-quotient infimum is bounded above by the quotient of every nonzero vector in the subspace. -/
theorem minSingularQuotientOn_le_of_mem [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    minSingularQuotientOn T U ≤ singularQuotient T x := by
  exact ciInf_le (bddBelow_range_singularQuotientOn T U) ⟨⟨x, hxU⟩, hx0⟩

/-- The restricted singular-quotient supremum is bounded below by the quotient of every nonzero vector in the subspace. -/
theorem le_maxSingularQuotientOn_of_mem [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    singularQuotient T x ≤ maxSingularQuotientOn T U := by
  exact le_ciSup (bddAbove_range_singularQuotientOn T U) ⟨⟨x, hxU⟩, hx0⟩

/-- On a nonzero line, every nonzero vector has the same singular quotient as the generator. -/
theorem singularQuotient_eq_of_mem_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x y : E} (hy : y ∈ 𝕜 ∙ x) (hy0 : y ≠ 0) :
    singularQuotient T y = singularQuotient T x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hc : c ≠ 0 := by
    intro hc
    exact hy0 (by simp [hc])
  exact singularQuotient_smul T x hc

/-- The infimum of the singular quotient over a nonzero line is the generator's singular quotient. -/
theorem minSingularQuotientOn_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x : E} (hx : x ≠ 0) :
    minSingularQuotientOn T (𝕜 ∙ x) = singularQuotient T x := by
  have hSubspace : Nonempty { y : (𝕜 ∙ x : Submodule 𝕜 E) // (y : E) ≠ 0 } :=
    ⟨⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩⟩
  unfold minSingularQuotientOn
  apply le_antisymm
  · exact ciInf_le (bddBelow_range_singularQuotientOn T (𝕜 ∙ x))
      ⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩
  · refine (@le_ciInf _ _ _ hSubspace) fun y => ?_
    exact (singularQuotient_eq_of_mem_span_singleton T y.val.property y.property).ge

/-- The supremum of the singular quotient over a nonzero line is the generator's singular quotient. -/
theorem maxSingularQuotientOn_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {x : E} (hx : x ≠ 0) :
    maxSingularQuotientOn T (𝕜 ∙ x) = singularQuotient T x := by
  have hSubspace : Nonempty { y : (𝕜 ∙ x : Submodule 𝕜 E) // (y : E) ≠ 0 } :=
    ⟨⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩⟩
  unfold maxSingularQuotientOn
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspace) fun y => ?_
    exact (singularQuotient_eq_of_mem_span_singleton T y.val.property y.property).le
  · exact le_ciSup (bddAbove_range_singularQuotientOn T (𝕜 ∙ x))
      ⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩

/-- On the full subspace, the subspace infimum is the global singular-quotient infimum. -/
theorem minSingularQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    minSingularQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  have hSubspace : Nonempty { x : (⊤ : Submodule 𝕜 E) // (x : E) ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, trivial⟩, hx⟩⟩
  unfold minSingularQuotientOn
  apply le_antisymm
  · refine (@le_ciInf _ _ _ hAmbient) fun x => ?_
    exact ciInf_le (bddBelow_range_singularQuotientOn T (⊤ : Submodule 𝕜 E))
      ⟨⟨(x : E), trivial⟩, x.property⟩
  · refine (@le_ciInf _ _ _ hSubspace) fun x => ?_
    exact ciInf_le (bddBelow_range_singularQuotient T) ⟨(x : E), x.property⟩

/-- On the full subspace, the subspace supremum is the global singular-quotient supremum. -/
theorem maxSingularQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    maxSingularQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  have hSubspace : Nonempty { x : (⊤ : Submodule 𝕜 E) // (x : E) ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, trivial⟩, hx⟩⟩
  unfold maxSingularQuotientOn
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspace) fun x => ?_
    exact le_ciSup (bddAbove_range_singularQuotient T) ⟨(x : E), x.property⟩
  · refine (@ciSup_le _ _ _ hAmbient) fun x => ?_
    exact le_ciSup (bddAbove_range_singularQuotientOn T (⊤ : Submodule 𝕜 E))
      ⟨⟨(x : E), trivial⟩, x.property⟩

end LinearMap
