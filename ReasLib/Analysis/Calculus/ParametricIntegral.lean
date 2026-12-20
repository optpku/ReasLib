/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Parametric.CompactSupport
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Differentiation of integrals with uniform compact support -/

public section

open MeasureTheory Set Filter
open scoped Topology

universe u v w

variable {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
  [OpensMeasurableSpace T] [T2Space T] {K : Set T}
  {μ : Measure T} [IsFiniteMeasureOnCompacts μ]

section Derivative

variable {𝕜 V F : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] {U : Set V}
  {f : V → T → F} {f' : V → T → V →L[𝕜] F}

omit [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] [T2Space T] [NormedSpace ℝ F] in
/-- The derivative of a family with a common support also vanishes outside that support. -/
private theorem derivative_zero_off (hU : IsOpen U)
    (hs : ∀ v t, v ∈ U → t ∉ K → f v t = 0)
    (hd : ∀ v ∈ U, ∀ t, HasFDerivAt (f · t) (f' v t) v) :
    ∀ v t, v ∈ U → t ∉ K → f' v t = 0 := fun v t hv ht =>
  (hd v hv t).unique ((hasFDerivAt_const (0 : F) v).congr_of_eventuallyEq
    ((hU.eventually_mem hv).mono (fun w hw => hs w t hw ht)))

/-- A continuous family of Fréchet derivatives on an open set can be integrated
when the original family has a common compact support in the integration variable. -/
theorem hasFDerivAt_integral_of_compact_support
    (hU : IsOpen U) (hK : IsCompact K) (hs : ∀ v t, v ∈ U → t ∉ K → f v t = 0)
    (hf : ContinuousOn f.uncurry (U ×ˢ univ)) (hf' : ContinuousOn f'.uncurry (U ×ˢ univ))
    (hd : ∀ v ∈ U, ∀ t, HasFDerivAt (f · t) (f' v t) v) {p : V} (hp : p ∈ U) :
    HasFDerivAt (fun v => ∫ t, f v t ∂μ) (∫ t, f' p t ∂μ) p := by
  have hz := derivative_zero_off hU hs hd
  obtain ⟨b, hb, hu⟩ := hf'.exists_integrable_bound_of_compact_support (μ := μ) hK hz hp
  rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hp)] at hu
  have hm {v} (hv : v ∈ U) := hf.integrable_slice_of_compact_support (μ := μ) hK hs hv
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (hu.and (hU.eventually_mem hp))
    ((hU.eventually_mem hp).mono fun _ hv => (hm hv).aestronglyMeasurable) (hm hp)
    (hf'.integrable_slice_of_compact_support hK hz hp).aestronglyMeasurable
    (.of_forall fun t _ hv => hv.1 t) hb (.of_forall fun t v hv => hd v hv.2 t)

/-- Integrate a continuous family of scalar derivatives by identifying scalar
derivatives with continuous linear maps on the scalar field. -/
theorem hasDerivAt_integral_of_compact_support
    {f f' : 𝕜 → T → F} {S : Set 𝕜} (hS : IsOpen S) (hK : IsCompact K)
    (hzero : ∀ p w, p ∈ S → w ∉ K → f p w = 0)
    (hf : ContinuousOn f.uncurry (S ×ˢ univ)) (hf' : ContinuousOn f'.uncurry (S ×ˢ univ))
    (hder : ∀ p ∈ S, ∀ w, HasDerivAt (f · w) (f' p w) p) {p₀ : 𝕜} (hp₀ : p₀ ∈ S) :
    HasDerivAt (fun p => ∫ w, f p w ∂μ) (∫ w, f' p₀ w ∂μ) p₀ := by
  let L : F →L[𝕜] 𝕜 →L[𝕜] F := ContinuousLinearMap.smulRightL 𝕜 𝕜 F 1
  have hd := hasFDerivAt_integral_of_compact_support (μ := μ)
    (f' := fun p t => L (f' p t)) hS hK hzero hf (L.continuous.comp_continuousOn hf')
    (fun p hp w => (hder p hp w).hasFDerivAt) hp₀
  by_cases hF : CompleteSpace F
  · have hz : ∀ p w, p ∈ S → w ∉ K → f' p w = 0 := fun p w hp hw =>
      (hder p hp w).unique ((hasDerivAt_const p (0 : F)).congr_of_eventuallyEq
        ((hS.eventually_mem hp).mono fun q hq => hzero q w hq hw))
    rw [L.integral_comp_comm (hf'.integrable_slice_of_compact_support hK hz hp₀)] at hd
    exact hd
  · simpa [integral, hF] using! hasDerivAt_const p₀ (0 : F)

section CompactSpace

variable [CompactSpace T]

/-- Integrate continuous families of derivatives on a compact space. -/
theorem hasFDerivAt_integral_of_compactSpace (hU : IsOpen U)
    (hf : ContinuousOn f.uncurry (U ×ˢ univ)) (hf' : ContinuousOn f'.uncurry (U ×ˢ univ))
    (hd : ∀ v ∈ U, ∀ t, HasFDerivAt (f · t) (f' v t) v) {p : V} (hp : p ∈ U) :
    HasFDerivAt (fun v => ∫ t, f v t ∂μ) (∫ t, f' p t ∂μ) p :=
  hasFDerivAt_integral_of_compact_support hU isCompact_univ (by simp) hf hf' hd hp

/-- Scalar derivatives can also be integrated over a compact space. -/
theorem hasDerivAt_integral_of_compactSpace {f f' : 𝕜 → T → F} {S : Set 𝕜} (hS : IsOpen S)
    (hf : ContinuousOn f.uncurry (S ×ˢ univ)) (hf' : ContinuousOn f'.uncurry (S ×ˢ univ))
    (hd : ∀ v ∈ S, ∀ t, HasDerivAt (f · t) (f' v t) v) {p : 𝕜} (hp : p ∈ S) :
    HasDerivAt (fun v => ∫ t, f v t ∂μ) (∫ t, f' p t ∂μ) p :=
  hasDerivAt_integral_of_compact_support hS isCompact_univ (by simp) hf hf' hd hp

end CompactSpace
end Derivative

section Smooth

variable {V : Type u} {X : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set V} {Ω : Set (V × X)} {g : T → X}

private theorem contDiffOn_integral_comp_nat
    {F : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (hU : IsOpen U) (hΩ : IsOpen Ω) (hK : IsCompact K) (hg : Continuous g)
    (hsub : ∀ v ∈ U, ∀ t, (v, g t) ∈ Ω) {f : V × X → F} (hf : ContDiffOn ℝ n f Ω)
    (hs : ∀ v t, v ∈ U → t ∉ K → f (v, g t) = 0) :
    ContDiffOn ℝ n (fun v => ∫ t, f (v, g t) ∂μ) U := by
  have hmap : MapsTo (fun p : V × T => (p.1, g p.2)) (U ×ˢ univ) Ω :=
    fun _ hp => hsub _ hp.1 _
  have hc : Continuous (fun p : V × T => (p.1, g p.2)) := continuous_fst.prodMk (hg.comp continuous_snd)
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_integral_of_compact_support hK
      (hf.continuousOn.comp hc.continuousOn hmap) hs
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    let D : V × X → V →L[ℝ] F := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ V X)
    have hD : ContDiffOn ℝ n D Ω := (hf.fderiv_of_isOpen hΩ le_rfl).clm_comp contDiffOn_const
    have hd (v) (hv : v ∈ U) (t) : HasFDerivAt (fun w => f (w, g t)) (D (v, g t)) v :=
      ((hf.contDiffAt (hΩ.mem_nhds (hsub v hv t))).differentiableAt (by simp)).hasFDerivAt.comp v
        ((hasFDerivAt_id v).prodMk (hasFDerivAt_const (g t) v))
    have hi (v) (hv : v ∈ U) : HasFDerivAt (fun w => ∫ t, f (w, g t) ∂μ)
        (∫ t, D (v, g t) ∂μ) v :=
      hasFDerivAt_integral_of_compact_support (f' := fun v t => D (v, g t)) hU hK hs
        (hf.continuousOn.comp hc.continuousOn hmap)
        (hD.continuousOn.comp hc.continuousOn hmap) hd hv
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun v hv => (hi v hv).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih hD (derivative_zero_off hU hs hd)).congr (fun v hv => (hi v hv).fderiv)

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- Integrating a smooth kernel against a fixed continuous parametrization preserves
its order of differentiability. Only continuity of the parametrization is required,
so the integration space itself need not have a smooth structure. -/
theorem ContDiffOn.integral_comp_of_compact_support {f : V × X → F}
    (hf : ContDiffOn ℝ n f Ω) (hU : IsOpen U) (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hg : Continuous g) (hsub : ∀ v ∈ U, ∀ t, (v, g t) ∈ Ω)
    (hs : ∀ v t, v ∈ U → t ∉ K → f (v, g t) = 0) :
    ContDiffOn ℝ n (fun v => ∫ t, f (v, g t) ∂μ) U := by
  suffices hnat : ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOn ℝ m
      (fun v => ∫ t, f (v, g t) ∂μ) U by
    cases n using ENat.recTopCoe with
    | top => exact contDiffOn_infty.mpr (fun m => hnat m le_top)
    | coe m => exact hnat m le_rfl
  intro m hm
  let L : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have hlift : ContDiffOn ℝ m (fun z => L.symm (f z)) Ω :=
    L.symm.contDiff.comp_contDiffOn (hf.of_le (by exact_mod_cast hm))
  have hi := contDiffOn_integral_comp_nat (μ := μ) m hU hΩ hK hg hsub hlift
    (fun v t hv ht => (congrArg L.symm (hs v t hv ht)).trans (map_zero _))
  refine (L.contDiff.comp_contDiffOn hi).congr fun v _ => ?_
  simp only [Function.comp_apply, ← L.integral_comp_comm, L.apply_symm_apply]

/-- A smooth kernel family integrated over a compact parameter space. -/
theorem ContDiffOn.integral_compactSpace [CompactSpace T] {f : V × X → F}
    (hf : ContDiffOn ℝ n f Ω) (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hg : Continuous g) (hsub : ∀ v ∈ U, ∀ t, (v, g t) ∈ Ω) :
    ContDiffOn ℝ n (fun v => ∫ t, f (v, g t) ∂μ) U :=
  hf.integral_comp_of_compact_support hU hΩ isCompact_univ hg hsub (by simp)

variable [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] {L : Set X}

/-- The smooth analogue of the compact-support continuity theorem. -/
theorem contDiffOn_integral_of_compact_support {f : V → X → F}
    (hU : IsOpen U) (hL : IsCompact L) (hs : ∀ v x, v ∈ U → x ∉ L → f v x = 0)
    (hf : ContDiffOn ℝ n f.uncurry (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun v => ∫ x, f v x ∂ν) U :=
  hf.integral_comp_of_compact_support hU (hU.prod isOpen_univ) hL continuous_id
    (fun _ hv _ => ⟨hv, mem_univ _⟩) hs

/-- For a jointly C¹ family the scalar derivative passes under the integral. -/
theorem hasDerivAt_integral_of_contDiffOn_of_compact_support
    {f : ℝ → X → F} {S : Set ℝ} (hS : IsOpen S) (hL : IsCompact L)
    (hs : ∀ v x, v ∈ S → x ∉ L → f v x = 0)
    (hf : ContDiffOn ℝ 1 f.uncurry (S ×ˢ univ)) {p : ℝ} (hp : p ∈ S) :
    HasDerivAt (fun v => ∫ x, f v x ∂ν) (∫ x, deriv (f · x) p ∂ν) p := by
  let d (v : ℝ) (x : X) := fderiv ℝ f.uncurry (v, x) (1, 0)
  have hd : ContinuousOn d.uncurry (S ×ˢ univ) :=
    (hf.continuousOn_fderiv_of_isOpen (hS.prod isOpen_univ) le_rfl).clm_apply continuousOn_const
  have hder (v) (hv : v ∈ S) (x) : HasDerivAt (f · x) (d v x) v := by
    have hx : (v, x) ∈ S ×ˢ (univ : Set X) := ⟨hv, mem_univ _⟩
    have hline : HasDerivAt (fun w : ℝ => (w, x)) (1, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v x)
    exact ((hf.contDiffAt ((hS.prod isOpen_univ).mem_nhds hx)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt v hline
  simpa only [show d p = fun x => deriv (f · x) p from funext fun x => (hder p hp x).deriv.symm]
    using hasDerivAt_integral_of_compact_support (μ := ν) hS hL hs hf.continuousOn hd hder hp

end Smooth

end
