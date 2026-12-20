/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import ReasLib.Analysis.InnerProductSpace.Orthonormal

/-!
# Spectrum and eigenbases of compact self-adjoint operators

Compact maps take orthonormal families to families tending to zero along the
cofinite filter. Applying this to unit eigenvectors gives finiteness away from
zero without a choice of enumeration or a separability assumption. For an
injective operator the finite-dimensional eigenspaces give a Hilbert basis
indexed by eigenvalues with their geometric multiplicities.
-/

public section

open Filter Set Module
open scoped Topology InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Unit representatives of nontrivial eigenspaces. -/
theorem Module.End.HasEigenvalue.exists_mem_norm_eq_one {T : E →ₗ[𝕜] E} {μ : 𝕜}
    (h : Module.End.HasEigenvalue T μ) : ∃ x ∈ Module.End.eigenspace T μ, ‖x‖ = 1 := by
  obtain ⟨x, hx, hn⟩ := h.exists_hasEigenvector
  refine ⟨(‖x‖ : 𝕜)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

variable [CompleteSpace E] [CompleteSpace F]

/-- Compact maps send orthonormal families to zero in norm. -/
theorem IsCompactOperator.tendsto_orthonormal {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) {v : ι → E} (hv : Orthonormal 𝕜 v) :
    Tendsto (fun i => T (v i)) cofinite (𝓝 0) := by
  obtain ⟨K, hK, hsub⟩ := hT.image_closedBall_subset_compact 1
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun i => hsub ⟨v i, ?_, rfl⟩) ?_
  · simp [Metric.mem_closedBall, hv.norm_eq_one]
  intro x _ hx
  have h : Tendsto (fun i => inner 𝕜 (T (v i)) x) cofinite (𝓝 0) := by
    simpa only [ContinuousLinearMap.adjoint_inner_right] using
      hv.tendsto_inner_right_zero_cofinite (ContinuousLinearMap.adjoint T x)
  have hc : MapClusterPt (inner 𝕜 x x) cofinite (fun i => inner 𝕜 (T (v i)) x) :=
    hx.continuousAt_comp (f := fun y => inner 𝕜 y x) (continuousAt_id.inner continuousAt_const)
  exact inner_self_eq_zero.mp (eq_of_nhds_neBot (Filter.NeBot.mono hc (inf_le_inf_left _ h)))

namespace IsCompactOperator

variable {T : E →L[𝕜] E}

/-- Count eigenvalues with multiplicities along any orthonormal family.
No normality, symmetry or completeness of the family is needed. -/
theorem tendsto_eigenvalues_of_orthonormal (hT : IsCompactOperator T)
    {v : ι → E} {w : ι → 𝕜} (hv : Orthonormal 𝕜 v)
    (he : ∀ i, T (v i) = w i • v i) : Tendsto w cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [he, norm_smul, hv.norm_eq_one, mul_one] using
    (tendsto_zero_iff_norm_tendsto_zero.mp (hT.tendsto_orthonormal hv))

/-- Distinct eigenvalues of a compact self-adjoint operator tend to zero. -/
theorem tendsto_eigenvalues (hT : IsCompactOperator T) (hs : T.IsSymmetric) :
    Tendsto (fun μ : {μ | Module.End.HasEigenvalue T.toLinearMap μ} => μ.val) cofinite (𝓝 0) := by
  choose v hv hn using fun μ : {μ | Module.End.HasEigenvalue T.toLinearMap μ} =>
    μ.property.exists_mem_norm_eq_one
  have ho : Orthonormal 𝕜 v := ⟨hn, fun i j hij =>
    hs.orthogonalFamily_eigenspaces (fun h => hij (Subtype.ext h)) ⟨_, hv i⟩ ⟨_, hv j⟩⟩
  have he : ∀ μ, T (v μ) = μ.val • v μ := fun μ => Module.End.mem_eigenspace_iff.mp (hv μ)
  exact hT.tendsto_eigenvalues_of_orthonormal ho he

theorem finite_eigenvalues_of_le_norm (hT : IsCompactOperator T) (hs : T.IsSymmetric)
    {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {μ | Module.End.HasEigenvalue T.toLinearMap μ ∧ ε ≤ ‖μ‖} := by
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp (hT.tendsto_eigenvalues hs)).eventually
    (gt_mem_nhds hε)
  refine ((eventually_cofinite.mp h).image Subtype.val).subset ?_
  exact fun μ hμ => ⟨⟨μ, hμ.1⟩, not_lt.mpr hμ.2, rfl⟩

theorem countable_nonzero_eigenvalues (hT : IsCompactOperator T) (hs : T.IsSymmetric) :
    Set.Countable {μ | Module.End.HasEigenvalue T.toLinearMap μ ∧ μ ≠ 0} := by
  have hf (n : ℕ) := hT.finite_eigenvalues_of_le_norm hs (one_div_pos.mpr
    (Nat.cast_add_one_pos (α := ℝ) n))
  refine (Set.countable_iUnion fun n => (hf n).countable).mono ?_
  intro μ hμ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hμ.2)
  exact Set.mem_iUnion.mpr ⟨n, hμ.1, hn.le⟩

end IsCompactOperator

omit [CompleteSpace E] in
theorem ContinuousLinearMap.eigenvalue_ne_zero_of_injective {T : E →L[𝕜] E}
    (hi : Function.Injective T) {μ : 𝕜} (hμ : Module.End.HasEigenvalue T.toLinearMap μ) :
    μ ≠ 0 := by
  rintro rfl
  have h0 : Module.End.eigenspace T.toLinearMap 0 = ⊥ := by
    rw [Module.End.eigenspace_zero, LinearMap.ker_eq_bot]
    exact hi
  exact hμ h0

namespace IsCompactOperator

variable {T : E →L[𝕜] E}

/-- All eigenvalues of an injective compact self-adjoint operator form a countable set. -/
theorem countable_eigenvalues_of_injective (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : Function.Injective T) :
    Set.Countable {μ | Module.End.HasEigenvalue T.toLinearMap μ} := by
  refine Set.Countable.mono ?_ (hT.countable_nonzero_eigenvalues hs)
  intro μ hμ
  exact ⟨hμ, T.eigenvalue_ne_zero_of_injective hi hμ⟩

end IsCompactOperator

/-- Index each eigenvalue by a basis of its eigenspace. -/
abbrev ContinuousLinearMap.EigenIndex (T : E →L[𝕜] E) :=
  Σ μ : Module.End.Eigenvalues T.toLinearMap,
    Fin (Module.finrank 𝕜 (Module.End.eigenspace T.toLinearMap μ.val))

omit [CompleteSpace E] in
/-- The ambient span of the combined bases is the supremum of their subspaces. -/
theorem OrthonormalBasis.span_sigma_eq_iSup {V : ι → Submodule 𝕜 E}
    {α : ι → Type*} [∀ i, Fintype (α i)] (b : ∀ i, OrthonormalBasis (α i) 𝕜 (V i)) :
    Submodule.span 𝕜 (Set.range fun j : Σ i, α i => (b j.1 j.2 : E)) = ⨆ i, V i := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem j.1 (b j.1 j.2).property
  refine iSup_le fun i => ?_
  have h : (Submodule.span 𝕜 (Set.range (b i))).map (V i).subtype = V i := by
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  rw [← h, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨⟨i, j⟩, rfl⟩

namespace IsCompactOperator

variable {T : E →L[𝕜] E}

theorem finiteDimensional_eigenspace_of_injective (hT : IsCompactOperator T)
    (hi : Function.Injective T) (μ : Module.End.Eigenvalues T.toLinearMap) :
    FiniteDimensional 𝕜 (Module.End.eigenspace T.toLinearMap μ.val) := by
  exact ContinuousLinearMap.finite_dimensional_eigenspace hT μ.val
    (T.eigenvalue_ne_zero_of_injective hi μ.property)

noncomputable def eigenspaceBasis (hT : IsCompactOperator T) (hi : Function.Injective T)
    (μ : Module.End.Eigenvalues T.toLinearMap) :
    OrthonormalBasis (Fin (Module.finrank 𝕜 (Module.End.eigenspace T.toLinearMap μ.val)))
      𝕜 (Module.End.eigenspace T.toLinearMap μ.val) := by
  let _ := hT.finiteDimensional_eigenspace_of_injective hi μ
  exact stdOrthonormalBasis 𝕜 _

noncomputable def eigenbasisVector (hT : IsCompactOperator T) (hi : Function.Injective T)
    (i : T.EigenIndex) : E :=
  hT.eigenspaceBasis hi i.1 i.2

theorem eigenbasisVector_mem (hT : IsCompactOperator T) (hi : Function.Injective T)
    (i : T.EigenIndex) :
    hT.eigenbasisVector hi i ∈ Module.End.eigenspace T.toLinearMap i.1.val :=
  (hT.eigenspaceBasis hi i.1 i.2).property

theorem eigenbasisVector_orthonormal (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : Function.Injective T) :
    Orthonormal 𝕜 (hT.eigenbasisVector hi) :=
  hs.orthogonalFamily_eigenspaces'.orthonormal_sigma_orthonormal
    (fun μ => (hT.eigenspaceBasis hi μ).orthonormal)

theorem span_eigenbasisVector (hT : IsCompactOperator T) (hi : Function.Injective T) :
    Submodule.span 𝕜 (Set.range (hT.eigenbasisVector hi)) =
      ⨆ μ, Module.End.eigenspace T.toLinearMap μ := by
  have h := OrthonormalBasis.span_sigma_eq_iSup (hT.eigenspaceBasis hi)
  change _ = ⨆ μ : {μ // Module.End.eigenspace T.toLinearMap μ ≠ ⊥},
    Module.End.eigenspace T.toLinearMap μ.val at h
  rw [iSup_ne_bot_subtype] at h
  exact h

/-- The spectral decomposition for a compact injective self-adjoint map, with
multiplicity indices retained and no choice of a global enumeration. -/
noncomputable def hilbertEigenbasis (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : Function.Injective T) : HilbertBasis T.EigenIndex 𝕜 E :=
  HilbertBasis.mkOfOrthogonalEqBot (hT.eigenbasisVector_orthonormal hs hi) (by
    rw [hT.span_eigenbasisVector hi]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs)

theorem hilbertEigenbasis_apply (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : Function.Injective T) (i : T.EigenIndex) :
    hT.hilbertEigenbasis hs hi i = hT.eigenbasisVector hi i := by
  unfold hilbertEigenbasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem apply_hilbertEigenbasis (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : Function.Injective T) (i : T.EigenIndex) :
    T (hT.hilbertEigenbasis hs hi i) = i.1.val • hT.hilbertEigenbasis hs hi i := by
  rw [hT.hilbertEigenbasis_apply hs hi]
  exact Module.End.mem_eigenspace_iff.mp (hT.eigenbasisVector_mem hi i)

end IsCompactOperator
