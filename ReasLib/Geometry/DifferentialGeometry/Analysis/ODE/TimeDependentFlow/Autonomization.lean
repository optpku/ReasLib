/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.ODE.Gronwall.Interval
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue


namespace DifferentialGeometry.Analysis.ODE

open Set Function Manifold Bundle
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] in
/-- A smooth time cutoff preserves joint smoothness of a time-dependent vector field. -/
theorem smul_tangentBundleSection_contMDiffWithinAt
    (X : ℝ → ∀ x : M, TangentSpace I x) (η : ℝ → ℝ)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hη : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => η q.1) u q₀)
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) u q₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M))
      u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hX ⊢
  obtain ⟨hXproj, hXfib⟩ := hX
  refine ⟨hXproj, ?_⟩
  set e := trivializationAt E (TangentSpace I) (q₀.2) with he
  have hfib := hη.smul hXfib
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 (q₀.2) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine hfib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with x hx
    simpa using (e.linear ℝ hx).2 (η x.1) (X x.1 x.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).2 (η q₀.1) (X q₀.1 q₀.2)

noncomputable def autonomizedFlowVF (X : ℝ → ∀ x : M, TangentSpace I x) :
    (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  fun p => ((1 : ℝ), X p.1 p.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem autonomizedFlow_snd_hasMFDerivAt (X : ℝ → ∀ x : M, TangentSpace I x)
    (c : ℝ → ℝ × M) (t : ℝ)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t)))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => (c s).2) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t).1 (c t).2)) := by
  have h := (hasMFDerivAt_snd (c t)).comp t hc
  have hmap : (ContinuousLinearMap.snd ℝ
      (TangentSpace 𝓘(ℝ, ℝ) (c t).1) (TangentSpace I (c t).2)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (c t).1 (c t).2) := by
    apply ContinuousLinearMap.ext
    intro s
    change (s • ((1 : ℝ), X (c t).1 (c t).2)).2 = s • X (c t).1 (c t).2
    rfl
  change HasMFDerivAt 𝓘(ℝ, ℝ) I (Prod.snd ∘ c) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t).1 (c t).2))
  exact h.congr_mfderiv hmap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem autonomizedFlow_fst_hasDerivAt (X : ℝ → ∀ x : M, TangentSpace I x)
    (c : ℝ → ℝ × M) (t : ℝ)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t)))) :
    HasDerivAt (fun s => (c s).1) (1 : ℝ) t := by
  have h := (hasMFDerivAt_fst (c t)).comp t hc
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have hmap : (ContinuousLinearMap.fst ℝ
      (TangentSpace 𝓘(ℝ, ℝ) (c t).1) (TangentSpace I (c t).2)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t))) =
      (1 : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro s
    change (s • ((1 : ℝ), X (c t).1 (c t).2)).1 = s
    simp
  have h' := h.congr_fderiv hmap
  change HasDerivAt (Prod.fst ∘ c) 1 t
  have hone : (1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 1 := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  exact hasDerivAt_iff_hasFDerivAt.mpr (h'.congr_fderiv hone)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem hasDerivAt_one_eq_self_on_Ioo (φ : ℝ → ℝ) {a b : ℝ}
    (h0mem : (0 : ℝ) ∈ Ioo a b)
    (hφ : ∀ s ∈ Ioo a b, HasDerivAt φ 1 s) (hval : φ 0 = 0) :
    ∀ s ∈ Ioo a b, φ s = s := by
  intro s hs
  simpa only [hval, zero_add, sub_zero] using
    ordConnected_Ioo.eq_add_sub_of_hasDerivWithinAt_one (φ := φ) h0mem
      (fun t ht => (hφ t ht).hasDerivWithinAt) hs

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem exists_local_integral_curve_of_contMDiffAt_autonomizedField [CompleteSpace E]
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (x : M)
    (hX : ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) 1
      (fun p : ℝ × M =>
        (⟨p, autonomizedFlowVF X p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
      (0, x)) :
    ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → M), γ 0 = x ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) := by
  obtain ⟨c, hc0, hcurve⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 hX
  rw [IsMIntegralCurveAt, Filter.eventually_iff_exists_mem] at hcurve
  obtain ⟨S, hS, hSon⟩ := hcurve
  rw [Metric.mem_nhds_iff] at hS
  obtain ⟨ε, hε, hball⟩ := hS
  refine ⟨ε, hε, fun s => (c s).2, by change (c 0).2 = x; rw [hc0], ?_⟩
  intro t ht
  have htS : t ∈ S := by
    apply hball
    rw [Real.ball_eq_Ioo]
    constructor
    · simpa using ht.1
    · simpa using ht.2
  have hct : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (autonomizedFlowVF X (c t))) := hSon t htS
  have h0mem : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> simp [hε]
  have htime : ∀ s ∈ Ioo (-ε) ε, (c s).1 = s := by
    apply hasDerivAt_one_eq_self_on_Ioo (fun s => (c s).1) h0mem
    · intro u hu
      have huS : u ∈ S := by
        apply hball
        rw [Real.ball_eq_Ioo]
        constructor
        · simpa using hu.1
        · simpa using hu.2
      exact autonomizedFlow_fst_hasDerivAt X c u (hSon u huS)
    · rw [hc0]
  have hsnd := autonomizedFlow_snd_hasMFDerivAt X c t hct
  rw [htime t ht] at hsnd
  exact hsnd

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem exists_local_integral_curve_of_contMDiff_autonomizedField [CompleteSpace E]
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hX : ∀ p : ℝ × M,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × E)) 1
        (fun p : ℝ × M =>
          (⟨p, autonomizedFlowVF X p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
        p)
    (x : M) :
    ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → M), γ 0 = x ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))) :=
  exists_local_integral_curve_of_contMDiffAt_autonomizedField X x (hX (0, x))

end DifferentialGeometry.Analysis.ODE
