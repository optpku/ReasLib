/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.LogLift.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Local degree and injectivity of holomorphic maps

A zero of order m of the derivative gives the local form w ↦ w^(m+1).
In particular, a holomorphic injection has nonvanishing derivative.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Complex

/-- Local power coordinates with the exponent fixed by the order of
the derivative. -/
theorem exists_power_chart_of_deriv_order {f : ℂ → ℂ} {p : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f p) (ho : analyticOrderAt (deriv f) p = m) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      AnalyticAt ℂ e p ∧ deriv e p ≠ 0 ∧
      ∀ z ∈ e.source, f z = f p + e z ^ (m + 1) := by
  have hf0 : AnalyticAt ℂ (fun z ↦ f z - f p) p := hf.sub analyticAt_const
  have hord : analyticOrderAt (fun z ↦ f z - f p) p = ((m + 1 : ℕ) : ENat) := by
    rw [← hf.analyticOrderAt_deriv_add_one, ho, Nat.cast_add, Nat.cast_one]
  obtain ⟨g, hg, hgp, hfg⟩ := hf0.analyticOrderAt_eq_natCast.mp hord
  obtain ⟨r, hr, hrp, hrpow⟩ := hg.exists_root hgp (Nat.succ_ne_zero m)
  let ψ := fun z => (z - p) * r z
  have hψ : AnalyticAt ℂ ψ p := (analyticAt_id.sub analyticAt_const).mul hr
  have hdψ : HasStrictDerivAt ψ (r p) p := by
    have hlin : HasStrictDerivAt (fun z : ℂ => z - p) 1 p :=
      (hasStrictDerivAt_id p).sub_const p
    have hh := hlin.mul hr.hasStrictDerivAt
    simpa only [sub_self, zero_mul, one_mul, add_zero, Pi.mul_apply, ψ] using! hh
  let e := (hdψ.hasStrictFDerivAt_equiv hrp).toOpenPartialHomeomorph ψ
  have hep : p ∈ e.source := (hdψ.hasStrictFDerivAt_equiv hrp).mem_toOpenPartialHomeomorph_source
  have hψp : ψ p = 0 := by simp [ψ]
  have hlocal : ∀ᶠ z in 𝓝 p, f z = f p + ψ z ^ (m + 1) := by
    filter_upwards [hfg, hrpow] with z hz hrz
    rw [show ψ z ^ (m + 1) = (z - p) ^ (m + 1) * g z by
      change ((z - p) * r z) ^ (m + 1) = _
      rw [mul_pow, hrz]]
    change f z - f p = (z - p) ^ (m + 1) * g z at hz
    linear_combination hz
  obtain ⟨U, hUp, hU⟩ := _root_.eventually_nhds_iff.mp hlocal
  let e' := e.restr U
  have he'p : p ∈ e'.source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hU.1]
    exact ⟨hep, hU.2⟩
  refine ⟨e', he'p, hψp, hψ, hdψ.hasDerivAt.deriv ▸ hrp, ?_⟩
  intro z hz
  exact hUp z ((OpenPartialHomeomorph.restr_source' e U hU.1) ▸ hz).2

theorem exists_local_homeomorph_pow_of_analytic_deriv_eq_zero
    {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (hnon : ¬ ∀ᶠ z in 𝓝 p, f z = f p) (hcrit : deriv f p = 0) :
    ∃ (m : ℕ) (e : OpenPartialHomeomorph ℂ ℂ), 2 ≤ m ∧ p ∈ e.source ∧ e p = 0 ∧
      AnalyticAt ℂ e p ∧ deriv e p ≠ 0 ∧
      ∀ z ∈ e.source, f z = f p + e z ^ m := by
  have hfin : analyticOrderAt (deriv f) p ≠ ⊤ := by
    intro h
    apply hnon
    have hz := hf.analyticOrderAt_deriv_add_one.symm
    rw [h, top_add] at hz
    simpa only [sub_eq_zero] using analyticOrderAt_eq_top.mp hz
  let m := analyticOrderNatAt (deriv f) p
  have hm : 0 < m := hf.deriv.one_le_analyticOrderAt_toNat hcrit hfin
  obtain ⟨e, he⟩ := exists_power_chart_of_deriv_order hf
    (Nat.cast_analyticOrderNatAt hfin).symm
  exact ⟨m + 1, e, by omega, he⟩

theorem deriv_ne_zero_of_analyticAt_of_injOn
    {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ} (hf : AnalyticAt ℂ f p)
    (hU : U ∈ 𝓝 p) (hinj : InjOn f U) : deriv f p ≠ 0 := by
  have hpU : p ∈ U := mem_of_mem_nhds hU
  have hnon : ¬ ∀ᶠ z in 𝓝 p, f z = f p := by
    intro hconst
    have heq : ∀ᶠ z in 𝓝 p, z = p := by
      filter_upwards [hU, hconst] with z hz hzf
      exact hinj hz hpU hzf
    have hne : ∀ᶠ z in 𝓝[≠] p, z ≠ p := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [mem_compl_iff, mem_singleton_iff] using hz
    obtain ⟨z, hz, he⟩ := (hne.and (heq.filter_mono nhdsWithin_le_nhds)).exists
    exact hz he
  intro hcrit
  obtain ⟨m, e, hm, hep, he0, _, _, heq⟩ :=
    exists_local_homeomorph_pow_of_analytic_deriv_eq_zero hf hnon hcrit
  have ht : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hep
  have hlim : Tendsto e.symm (𝓝 0) (𝓝 p) := by
    simpa [← he0, e.left_inv hep] using (e.continuousAt_symm ht).tendsto
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ e.target ∧ e.symm w ∈ U :=
    (eventually_mem_set.mpr (e.open_target.mem_nhds ht)).and (hlim.eventually
      (eventually_mem_set.mpr hU))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ := Complex.isPrimitiveRoot_exp m (by omega)
  have hzlim : Tendsto (fun z ↦ ζ * z) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hl : Continuous (fun z : ℂ ↦ ζ * z) := by fun_prop
    simpa only [mul_zero] using hl.tendsto 0
  obtain ⟨z, hz, ⟨hz₁, hz₂⟩, hz₃, hz₄⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((he.and (hzlim.eventually he)).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)))).exists
  have hh : e.symm (ζ * z) = e.symm z := by
    apply hinj hz₄ hz₂
    rw [heq _ (e.map_target hz₃), heq _ (e.map_target hz₁), e.right_inv hz₁, e.right_inv hz₃,
      mul_pow, show ζ ^ m = 1 from hζ.pow_eq_one, one_mul]
  have hζz : ζ * z = z := by simpa only [e.right_inv hz₁, e.right_inv hz₃] using congrArg e hh
  exact (hζ.ne_one (by omega)) (mul_right_cancel₀ (show z ≠ 0 from hz)
    (hζz.trans (one_mul z).symm))

theorem _root_.AnalyticAt.exists_injOn_iff_deriv_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) : (∃ U ∈ 𝓝 z, InjOn f U) ↔ deriv f z ≠ 0 := by
  refine ⟨fun ⟨U, hu, h⟩ ↦ deriv_ne_zero_of_analyticAt_of_injOn hf hu h, fun h ↦ ?_⟩
  have hd := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv h
  exact ⟨_, (hd.toOpenPartialHomeomorph f).open_source.mem_nhds
    hd.mem_toOpenPartialHomeomorph_source, (hd.toOpenPartialHomeomorph f).injOn⟩

theorem deriv_ne_zero_of_differentiableOn_of_injOn
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {p : ℂ} (hp : p ∈ U) : deriv f p ≠ 0 :=
  deriv_ne_zero_of_analyticAt_of_injOn (hf.analyticOnNhd hU p hp) (hU.mem_nhds hp) hinj

theorem differentiableOn_symm_of_differentiableOn
    (e : OpenPartialHomeomorph ℂ ℂ) (he : DifferentiableOn ℂ e e.source) :
    DifferentiableOn ℂ e.symm e.target := by
  intro z hz
  have hsource := e.map_target hz
  have hd := (he (e.symm z) hsource).differentiableAt (e.open_source.mem_nhds hsource)
  have hne := deriv_ne_zero_of_differentiableOn_of_injOn e.open_source he e.injOn hsource
  exact (e.hasDerivAt_symm hz hne hd.hasDerivAt).differentiableAt.differentiableWithinAt

theorem isOpenMap_domRestrict_of_differentiableOn_of_injOn
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) : IsOpenMap (U.domRestrict f) := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  have hA := hf.analyticOnNhd hU x x.property
  have hn := deriv_ne_zero_of_differentiableOn_of_injOn hU hf hinj x.property
  have hmap := (hA.hasStrictDerivAt.hasStrictFDerivAt_equiv hn).map_nhds_eq_of_equiv
  have heq : Filter.map (U.domRestrict f) (𝓝 x) = Filter.map f (𝓝 (x : ℂ)) := by
    rw [show U.domRestrict f = f ∘ (Subtype.val : U → ℂ) from rfl, ← Filter.map_map,
      map_nhds_subtype_val, hU.nhdsWithin_eq x.property]
  exact (heq.trans hmap).ge

theorem exists_openPartialHomeomorph_of_differentiableOn_of_bijOn
    {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hbij : BijOn f U V) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = V ∧
      (∀ z, e z = f z) ∧ DifferentiableOn ℂ e e.source ∧
      DifferentiableOn ℂ e.symm e.target := by
  let q := hbij.toPartialEquiv f U V
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict q hf.continuousOn
    (isOpenMap_domRestrict_of_differentiableOn_of_injOn hU hf hbij.injOn) hU
  have he : DifferentiableOn ℂ e e.source := hf
  exact ⟨e, rfl, rfl, fun _ => rfl, he, differentiableOn_symm_of_differentiableOn e he⟩

end Complex
