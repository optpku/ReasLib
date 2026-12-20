/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Rayleigh quotients and the self-adjoint operator norm

For a bounded self-adjoint operator on a real Hilbert space, the operator
norm is the supremum of the absolute value of its quadratic form on the
closed unit ball. The proof uses invariance of the Rayleigh quotient under
nonzero rescaling to evaluate it on unit vectors.

For continuous linear endomorphisms, the infimum of the Rayleigh quotient on nonzero
vectors gives the optimal quadratic-form lower bound on a nontrivial space.

For algebraic linear endomorphisms, the module defines the Rayleigh quotient and its
infimum and supremum on the nonzero vectors of a subspace.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 2.
-/

public section

open scoped InnerProduct InnerProductSpace

universe u

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The infimum of the Rayleigh quotient of a continuous linear endomorphism `T` over
nonzero vectors. -/
@[expose] noncomputable def rayleighInf (T : E →L[𝕜] E) : ℝ :=
  ⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x

theorem rayleighInf_le_rayleighQuotient (T : E →L[𝕜] E) {x : E} (hx : x ≠ 0) :
    T.rayleighInf ≤ T.rayleighQuotient x := by
  refine ciInf_le ?_ (⟨x, hx⟩ : {y : E // y ≠ 0})
  refine ⟨-‖T‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (abs_le.mp (T.rayleighQuotient_le_norm y)).1

/-- The Rayleigh infimum of `T` times the squared norm of any vector `x` is at most the
real part of the quadratic form of `T` at `x`. -/
theorem rayleighInf_mul_norm_sq_le_reApplyInnerSelf (T : E →L[𝕜] E) (x : E) :
    T.rayleighInf * ‖x‖ ^ 2 ≤ T.reApplyInnerSelf x := by
  by_cases hx : x = 0
  · simp [hx, reApplyInnerSelf_apply]
  · exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp
      (T.rayleighInf_le_rayleighQuotient hx)

/-- On a nontrivial space, `μ` lies below the Rayleigh infimum of `T` exactly when
`μ * ‖x‖ ^ 2` lies below the real part of its quadratic form for every vector `x`. -/
theorem le_rayleighInf_iff [Nontrivial E] (T : E →L[𝕜] E) (μ : ℝ) :
    μ ≤ T.rayleighInf ↔ ∀ x : E, μ * ‖x‖ ^ 2 ≤ T.reApplyInnerSelf x := by
  constructor
  · intro hμ x
    exact (mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖x‖)).trans
      (T.rayleighInf_mul_norm_sq_le_reApplyInnerSelf x)
  · intro h
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    change μ ≤ sInf (Set.range fun x : {x : E // x ≠ 0} ↦ T.rayleighQuotient x)
    refine le_csInf ⟨T.rayleighQuotient x₀, ⟨⟨x₀, hx₀⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr x.property))).mpr (h x)


/-- Normalizing the test vectors gives the same optimal lower bound. -/
theorem rayleighInf_eq_sInf_sphere (T : E →L[𝕜] E) :
    T.rayleighInf = sInf (T.reApplyInnerSelf '' Metric.sphere 0 1) := by
  rw [rayleighInf, T.iInf_rayleigh_eq_iInf_rayleigh_sphere one_pos,
    ← sInf_image']
  congr 1
  apply Set.image_congr
  intro x hx
  rw [Metric.mem_sphere, dist_zero_right] at hx
  simp [rayleighQuotient, hx]


theorem exists_mem_sphere_eq_rayleighInf [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →L[𝕜] E) :
    ∃ v ∈ Metric.sphere (0 : E) 1, T.reApplyInnerSelf v = T.rayleighInf := by
  have := FiniteDimensional.proper_rclike 𝕜 E
  rw [rayleighInf_eq_sInf_sphere]
  exact ((isCompact_sphere (0 : E) 1).image T.reApplyInnerSelf_continuous).sInf_mem
    ((Set.nonempty_coe_sort.mp
      (NormedSpace.sphere_nonempty_rclike (𝕜 := 𝕜) (E := E) zero_le_one)).image _)

/-- The average diagonal entry is bounded below by the numerical minimum.
The inequality holds without symmetry and also in dimension zero. -/
theorem finrank_mul_rayleighInf_le_re_trace [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) :
    (Module.finrank 𝕜 E : ℝ) * T.rayleighInf ≤
      RCLike.re (LinearMap.trace 𝕜 E T.toLinearMap) := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap b, map_sum]
  calc
    _ = ∑ _ : Fin (Module.finrank 𝕜 E), T.rayleighInf := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [inner_re_symm]
      simpa only [reApplyInnerSelf_apply, b.orthonormal.norm_eq_one i, one_pow, mul_one,
        ContinuousLinearMap.coe_coe] using T.rayleighInf_mul_norm_sq_le_reApplyInnerSelf (b i)

/-- An isometric change of coordinates preserves the lower numerical bound. -/
theorem rayleighInf_eq_of_intertwines {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : ∀ x, S (e x) = e (T x)) :
    S.rayleighInf = T.rayleighInf := by
  rw [rayleighInf_eq_sInf_sphere, rayleighInf_eq_sInf_sphere]
  have he : e '' Metric.sphere 0 1 = Metric.sphere 0 1 := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp
  conv_lhs => rw [← he, Set.image_image]
  simp only [reApplyInnerSelf_apply, h, e.inner_map_map]
  rfl

@[simp] theorem rayleighInf_zero : (0 : E →L[𝕜] E).rayleighInf = 0 := by
  by_cases h : Nonempty {v : E // v ≠ 0}
  · simp [rayleighInf]
  · let := not_nonempty_iff.mp h
    simp [rayleighInf, Real.sInf_empty]

section Bounds

/-- Rayleigh infima are stable under perturbations of arbitrary bounded operators.
Self-adjointness is only needed to identify an extremum with an eigenvalue. -/
theorem rayleighInf_sub_norm_le (T S : E →L[𝕜] E) :
    T.rayleighInf - ‖T - S‖ ≤ S.rayleighInf := by
  rcases subsingleton_or_nontrivial E with h | h
  · rw [Subsingleton.elim T S, sub_self, norm_zero, sub_zero]
  rw [le_rayleighInf_iff]
  intro x
  have hb : (T - S).reApplyInnerSelf x ≤ ‖T - S‖ * ‖x‖ ^ 2 := by
    rw [reApplyInnerSelf_apply]
    grw [RCLike.re_le_norm, norm_inner_le_norm, le_opNorm]
    rw [sq, mul_assoc]
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub] at hb
  have ht := T.rayleighInf_mul_norm_sq_le_reApplyInnerSelf x
  rw [reApplyInnerSelf_apply] at ht
  rw [sub_mul, reApplyInnerSelf_apply]
  linarith

theorem lipschitzWith_rayleighInf :
    LipschitzWith 1 (fun T : E →L[𝕜] E => T.rayleighInf) := by
  refine LipschitzWith.of_dist_le_mul fun T S => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h := S.rayleighInf_sub_norm_le T
  rw [norm_sub_rev] at h
  constructor <;> linarith [T.rayleighInf_sub_norm_le S]

theorem concaveOn_rayleighInf [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    ConcaveOn ℝ Set.univ (fun T : E →L[𝕜] E => T.rayleighInf) := by
  rcases subsingleton_or_nontrivial E with h | h
  · have he : (fun T : E →L[𝕜] E => T.rayleighInf) = (fun _ => 0) :=
      funext fun T => (congrArg rayleighInf (Subsingleton.elim T 0)).trans rayleighInf_zero
    rw [he]
    exact concaveOn_const _ convex_univ
  refine ⟨convex_univ, fun T _ S _ a b ha hb _ => (le_rayleighInf_iff _ _).mpr ?_⟩
  intro x
  have h := add_le_add (mul_le_mul_of_nonneg_left
    (T.rayleighInf_mul_norm_sq_le_reApplyInnerSelf x) ha)
    (mul_le_mul_of_nonneg_left (S.rayleighInf_mul_norm_sq_le_reApplyInnerSelf x) hb)
  simpa only [reApplyInnerSelf_apply, add_apply, smul_apply, inner_add_left,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_real_left, RCLike.re_ofReal_mul,
    map_add, smul_eq_mul, add_mul, mul_assoc] using h

end Bounds

theorem continuous_rayleighInf : Continuous (fun T : E →L[𝕜] E => T.rayleighInf) :=
  lipschitzWith_rayleighInf.continuous

end ContinuousLinearMap

namespace IsSelfAdjoint

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The norm of a self-adjoint operator on a real Hilbert space is the supremum of the
absolute value of its quadratic form over the closed unit ball. -/
theorem norm_eq_sSup_abs_inner_closedBall {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    ‖T‖ = sSup ((fun x : H ↦ |⟪T x, x⟫_ℝ|) '' Metric.closedBall (0 : H) 1) := by
  let s : Set ℝ := (fun x : H ↦ |⟪T x, x⟫_ℝ|) '' Metric.closedBall (0 : H) 1
  have hs_bound : ∀ r ∈ s, r ≤ ‖T‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    calc
      |⟪T x, x⟫_ℝ| ≤ ‖T x‖ * ‖x‖ := by
        simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (T x) x)
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := by
        gcongr
        exact T.le_opNorm x
      _ ≤ (‖T‖ * 1) * 1 := by gcongr
      _ = ‖T‖ := by simp
  have hs_bdd : BddAbove s := ⟨‖T‖, hs_bound⟩
  have hzero : 0 ∈ s := ⟨0, by simp, by simp⟩
  change ‖T‖ = sSup s
  refine le_antisymm ?_ (csSup_le ⟨0, hzero⟩ hs_bound)
  rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simpa [hx] using (le_csSup hs_bdd hzero)
  · let y : H := ‖x‖⁻¹ • x
    have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy_norm : ‖y‖ = 1 := by
      calc
        ‖y‖ = ‖x‖⁻¹ * ‖x‖ := by simp [y, norm_smul]
        _ = 1 := inv_mul_cancel₀ hx_norm
    have hy_mem : y ∈ Metric.closedBall (0 : H) 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, hy_norm]
    have hy_rq : T.rayleighQuotient y = ⟪T y, y⟫_ℝ := by
      calc
        T.rayleighQuotient y = T.reApplyInnerSelf y / ‖y‖ ^ 2 := rfl
        _ = T.reApplyInnerSelf y := by simp [hy_norm]
        _ = ⟪T y, y⟫_ℝ := hT.isSymmetric.coe_reApplyInnerSelf_apply y
    have hxy : T.rayleighQuotient y = T.rayleighQuotient x :=
      T.rayleigh_smul x (inv_ne_zero hx_norm)
    rw [← hxy, hy_rq]
    exact le_csSup hs_bdd ⟨y, hy_mem, rfl⟩

end IsSelfAdjoint

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Rayleigh quotient `Re <Tx, x> / ‖x‖²` of a linear endomorphism. -/
@[expose] noncomputable def rayleighQuotient (T : E →ₗ[𝕜] E) (x : E) : ℝ :=
  RCLike.re (inner 𝕜 (T x) x) / ‖x‖ ^ 2

/-- The linear-map Rayleigh quotient agrees with Mathlib's continuous-linear-map version. -/
theorem rayleighQuotient_toContinuousLinearMap [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (x : E) :
    LinearMap.rayleighQuotient T x = T.toContinuousLinearMap.rayleighQuotient x := by
  rfl

/-- Rayleigh quotients are linear in the operator argument. -/
theorem rayleighQuotient_sub (A B : E →ₗ[𝕜] E) (x : E) :
    rayleighQuotient (A - B) x =
      rayleighQuotient A x - rayleighQuotient B x := by
  unfold rayleighQuotient
  simp [LinearMap.sub_apply, inner_sub_left, sub_div]

/-- Rayleigh quotients change by at most the operator norm of the perturbation. -/
theorem abs_rayleighQuotient_sub_le_opNorm [FiniteDimensional 𝕜 E]
    (A B : E →ₗ[𝕜] E) (x : E) :
    |rayleighQuotient A x - rayleighQuotient B x| ≤
      ‖(A - B).toContinuousLinearMap‖ := by
  rw [← rayleighQuotient_sub]
  rw [(A - B).rayleighQuotient_toContinuousLinearMap x]
  exact (A - B).toContinuousLinearMap.rayleighQuotient_le_norm x

/-- The Rayleigh quotient is unchanged under nonzero scalar multiplication. -/
theorem rayleighQuotient_smul [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (x : E) {c : 𝕜} (hc : c ≠ 0) :
    rayleighQuotient T (c • x) = rayleighQuotient T x := by
  rw [T.rayleighQuotient_toContinuousLinearMap (c • x),
    T.rayleighQuotient_toContinuousLinearMap x]
  exact T.toContinuousLinearMap.rayleigh_smul x hc

/-- The Rayleigh quotients of a finite-dimensional linear endomorphism are bounded above. -/
theorem bddAbove_range_rayleighQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) :
    BddAbove (Set.range fun x : { x : E // x ≠ 0 } => LinearMap.rayleighQuotient T x) := by
  refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  change LinearMap.rayleighQuotient T (x : E) ≤ ‖T.toContinuousLinearMap‖
  rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
  exact le_trans (le_abs_self _)
    (T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E))

/-- The Rayleigh quotients of a finite-dimensional linear endomorphism are bounded below. -/
theorem bddBelow_range_rayleighQuotient [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) :
    BddBelow (Set.range fun x : { x : E // x ≠ 0 } => LinearMap.rayleighQuotient T x) := by
  refine ⟨-‖T.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  change -‖T.toContinuousLinearMap‖ ≤ LinearMap.rayleighQuotient T (x : E)
  rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
  have h := T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E)
  exact neg_le.mp (le_trans (neg_le_abs _) h)

/-- The infimum of the Rayleigh quotient over the nonzero vectors of a subspace. -/
@[expose] noncomputable def minRayleighQuotientOn (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) : ℝ :=
  ⨅ x : { x : U // (x : E) ≠ 0 }, rayleighQuotient T x

/-- The supremum of the Rayleigh quotient over the nonzero vectors of a subspace. -/
@[expose] noncomputable def maxRayleighQuotientOn (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) : ℝ :=
  ⨆ x : { x : U // (x : E) ≠ 0 }, rayleighQuotient T x

/-- Rayleigh quotients restricted to a subspace are bounded above. -/
theorem bddAbove_range_rayleighQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : { x : U // (x : E) ≠ 0 } => rayleighQuotient T x) := by
  obtain ⟨C, hC⟩ := bddAbove_range_rayleighQuotient T
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC ⟨⟨(x : E), x.property⟩, rfl⟩

/-- Rayleigh quotients restricted to a subspace are bounded below. -/
theorem bddBelow_range_rayleighQuotientOn [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) :
    BddBelow (Set.range fun x : { x : U // (x : E) ≠ 0 } => rayleighQuotient T x) := by
  obtain ⟨C, hC⟩ := bddBelow_range_rayleighQuotient T
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC ⟨⟨(x : E), x.property⟩, rfl⟩

/-- The restricted Rayleigh infimum is bounded above by the quotient of every nonzero vector in the subspace. -/
theorem minRayleighQuotientOn_le_of_mem [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    minRayleighQuotientOn T U ≤ rayleighQuotient T x := by
  exact ciInf_le (bddBelow_range_rayleighQuotientOn T U) ⟨⟨x, hxU⟩, hx0⟩

/-- The restricted Rayleigh supremum is bounded below by the quotient of every nonzero vector in the subspace. -/
theorem le_maxRayleighQuotientOn_of_mem [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    rayleighQuotient T x ≤ maxRayleighQuotientOn T U := by
  exact le_ciSup (bddAbove_range_rayleighQuotientOn T U) ⟨⟨x, hxU⟩, hx0⟩

/-- On a nonzero line, every nonzero vector has the same Rayleigh quotient as the generator. -/
theorem rayleighQuotient_eq_of_mem_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {x y : E} (hy : y ∈ 𝕜 ∙ x) (hy0 : y ≠ 0) :
    rayleighQuotient T y = rayleighQuotient T x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hc : c ≠ 0 := by
    intro hc
    exact hy0 (by simp [hc])
  exact rayleighQuotient_smul T x hc

/-- The infimum of the Rayleigh quotient over a nonzero line is the generator's Rayleigh quotient. -/
theorem minRayleighQuotientOn_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {x : E} (hx : x ≠ 0) :
    minRayleighQuotientOn T (𝕜 ∙ x) = rayleighQuotient T x := by
  have hSubspace : Nonempty { y : (𝕜 ∙ x : Submodule 𝕜 E) // (y : E) ≠ 0 } :=
    ⟨⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩⟩
  unfold minRayleighQuotientOn
  apply le_antisymm
  · exact ciInf_le (bddBelow_range_rayleighQuotientOn T (𝕜 ∙ x))
      ⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩
  · refine (@le_ciInf _ _ _ hSubspace) fun y => ?_
    exact (rayleighQuotient_eq_of_mem_span_singleton T y.val.property y.property).ge

/-- The supremum of the Rayleigh quotient over a nonzero line is the generator's Rayleigh quotient. -/
theorem maxRayleighQuotientOn_span_singleton [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {x : E} (hx : x ≠ 0) :
    maxRayleighQuotientOn T (𝕜 ∙ x) = rayleighQuotient T x := by
  have hSubspace : Nonempty { y : (𝕜 ∙ x : Submodule 𝕜 E) // (y : E) ≠ 0 } :=
    ⟨⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩⟩
  unfold maxRayleighQuotientOn
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspace) fun y => ?_
    exact (rayleighQuotient_eq_of_mem_span_singleton T y.val.property y.property).le
  · exact le_ciSup (bddAbove_range_rayleighQuotientOn T (𝕜 ∙ x))
      ⟨⟨x, Submodule.mem_span_singleton_self x⟩, hx⟩

/-- On the full subspace, the subspace infimum is the global Rayleigh infimum. -/
theorem minRayleighQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    minRayleighQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  have hSubspace : Nonempty { x : (⊤ : Submodule 𝕜 E) // (x : E) ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, trivial⟩, hx⟩⟩
  unfold minRayleighQuotientOn
  apply le_antisymm
  · refine (@le_ciInf _ _ _ hAmbient) fun x => ?_
    exact ciInf_le (bddBelow_range_rayleighQuotientOn T (⊤ : Submodule 𝕜 E))
      ⟨⟨(x : E), trivial⟩, x.property⟩
  · refine (@le_ciInf _ _ _ hSubspace) fun x => ?_
    exact ciInf_le (bddBelow_range_rayleighQuotient T) ⟨(x : E), x.property⟩

/-- On the full subspace, the subspace supremum is the global Rayleigh supremum. -/
theorem maxRayleighQuotientOn_top [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    maxRayleighQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  have hSubspace : Nonempty { x : (⊤ : Submodule 𝕜 E) // (x : E) ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, trivial⟩, hx⟩⟩
  unfold maxRayleighQuotientOn
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspace) fun x => ?_
    exact le_ciSup (bddAbove_range_rayleighQuotient T) ⟨(x : E), x.property⟩
  · refine (@ciSup_le _ _ _ hAmbient) fun x => ?_
    exact le_ciSup (bddAbove_range_rayleighQuotientOn T (⊤ : Submodule 𝕜 E))
      ⟨⟨(x : E), trivial⟩, x.property⟩

end LinearMap
