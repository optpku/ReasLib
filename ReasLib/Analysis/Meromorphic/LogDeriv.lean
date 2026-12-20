/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The logarithmic derivative near a zero or pole

A meromorphic function factors locally as a power times an analytic unit.
The order of the power is the coefficient of the simple pole of the
logarithmic derivative, including when the function itself has a pole.
-/

public section

open Filter Topology Asymptotics

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {f : 𝕜 → 𝕜} {p : 𝕜}

theorem MeromorphicAt.neg_one_le_order_logDeriv [CharZero 𝕜] (hf : MeromorphicAt f p)
    (h : meromorphicOrderAt f p ≠ ⊤) :
    -1 ≤ meromorphicOrderAt (_root_.logDeriv f) p := by
  by_cases hz : meromorphicOrderAt f p = 0
  · exact le_trans (WithTop.coe_le_coe.mpr (by norm_num : (-1 : ℤ) ≤ 0)) (meromorphicOrderAt_logDeriv_nonneg hf hz)
  exact (meromorphicOrderAt_logDeriv_eq_neg_one hf hz h).ge

/-- The regular part of the logarithmic derivative is the logarithmic
derivative of an analytic unit at the center. -/
theorem MeromorphicAt.exists_logDeriv_eq_add (hf : MeromorphicAt f p) {m : ℤ}
    (hm : meromorphicOrderAt f p = m) :
    ∃ h : 𝕜 → 𝕜, AnalyticAt 𝕜 h p ∧
      _root_.logDeriv f =ᶠ[𝓝[≠] p] fun z ↦ m / (z - p) + h z := by
  obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  refine ⟨_root_.logDeriv g, hg.deriv.div hg hne, ?_⟩
  simp only [smul_eq_mul] at he
  filter_upwards [logDeriv_congr_nhdsNE he, self_mem_nhdsWithin,
    (hg.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hez hz hz₀ haz
  have hzp : z - p ≠ 0 := sub_ne_zero.mpr hz
  have hd : HasDerivAt (fun w ↦ w - p) 1 z := (hasDerivAt_id' z).sub_const p
  rw [hez, logDeriv_fun_mul (f := fun w ↦ (w - p) ^ m) (g := g) z (zpow_ne_zero m hzp) hz₀
    (hd.differentiableAt.zpow (.inl hzp)) haz.differentiableAt,
    logDeriv_fun_zpow hd.differentiableAt, logDeriv_apply (fun w ↦ w - p),
    hd.deriv, mul_one_div]

omit [CompleteSpace 𝕜] in
/-- A differentiable numerator fixes the principal part of a simple pole. -/
theorem DifferentiableAt.isBigO_sub_principal {g : 𝕜 → 𝕜}
    (hg : DifferentiableAt 𝕜 g p) (he : f =ᶠ[𝓝[≠] p] fun z ↦ g z / (z - p)) :
    (f - fun z ↦ g p / (z - p)) =O[𝓝[≠] p] (1 : 𝕜 → 𝕜) := by
  have h := hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  refine (h.isBigO_one 𝕜).congr' ?_ .rfl
  filter_upwards [he] with z hz
  rw [Pi.sub_apply, hz, slope_def_field, sub_div]

/-- A single analytic numerator supplies both the limit and the bounded
remainder of the logarithmic derivative. It need not be a unit. -/
theorem MeromorphicAt.exists_logDeriv_eq_div (hf : MeromorphicAt f p) {m : ℤ}
    (hm : meromorphicOrderAt f p = m) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g p ∧ g p = m ∧
      _root_.logDeriv f =ᶠ[𝓝[≠] p] fun z ↦ g z / (z - p) := by
  obtain ⟨h, hh, he⟩ := hf.exists_logDeriv_eq_add hm
  refine ⟨fun z ↦ (m : 𝕜) + (z - p) * h z, analyticAt_const.add
    ((analyticAt_id.sub analyticAt_const).mul hh), by simp, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzp
  rw [hz, add_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hzp)]

/-- Removing the pole leaves a bounded remainder after multiplication by
a differentiable weight. The formula includes weights vanishing at `p`. -/
theorem MeromorphicAt.isBigO_neg_logDeriv_mul_sub (hf : MeromorphicAt f p)
    {m : ℤ} (hm : meromorphicOrderAt f p = m) {w : 𝕜 → 𝕜} (hw : DifferentiableAt 𝕜 w p) :
    ((fun z ↦ -_root_.logDeriv f z * w z) - fun z ↦ -(m : 𝕜) * w p / (z - p))
      =O[𝓝[≠] p] (1 : 𝕜 → 𝕜) := by
  obtain ⟨g, hg, hgp, he⟩ := hf.exists_logDeriv_eq_div hm
  rw [← hgp]
  refine (hg.differentiableAt.neg.mul hw).isBigO_sub_principal ?_
  filter_upwards [he] with z hz
  rw [hz, Pi.mul_apply, Pi.neg_apply]
  ring

/-- The residue limit holds also at points of order zero. -/
theorem MeromorphicAt.tendsto_sub_mul_logDeriv (hf : MeromorphicAt f p) {m : ℤ}
    (hm : meromorphicOrderAt f p = m) :
    Tendsto (fun z ↦ (z - p) * _root_.logDeriv f z) (𝓝[≠] p) (𝓝 (m : 𝕜)) := by
  obtain ⟨g, hg, hgp, he⟩ := hf.exists_logDeriv_eq_div hm
  rw [← hgp]
  refine hg.continuousAt.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzp
  rw [hz, mul_div_cancel₀ _ (sub_ne_zero.mpr hzp)]

/-- At an analytic point of finite order the pole coefficient is the
natural multiplicity, also for order zero. -/
theorem AnalyticAt.tendsto_sub_mul_logDeriv (hf : AnalyticAt 𝕜 f p)
    (h : analyticOrderAt f p ≠ ⊤) :
    Tendsto (fun z ↦ (z - p) * _root_.logDeriv f z) (𝓝[≠] p)
      (𝓝 (analyticOrderNatAt f p : 𝕜)) := by
  have hm : meromorphicOrderAt f p = (analyticOrderNatAt f p : ℤ) := by
    rw [hf.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt h, ENat.map_natCast]
  simpa using hf.meromorphicAt.tendsto_sub_mul_logDeriv hm

/-- A continuous extension of the logarithmic derivative excludes a zero
of any finite order. -/
theorem AnalyticAt.ne_zero_of_logDeriv_eq [CharZero 𝕜] (hf : AnalyticAt 𝕜 f p)
    (h : analyticOrderAt f p ≠ ⊤) {g : 𝕜 → 𝕜} (hg : ContinuousAt g p)
    (he : _root_.logDeriv f =ᶠ[𝓝[≠] p] g) : f p ≠ 0 := by
  have h₁ := (hf.tendsto_sub_mul_logDeriv h).congr'
    (EventuallyEq.rfl.mul he : (fun z ↦ (z - p) * _root_.logDeriv f z) =ᶠ[𝓝[≠] p]
      fun z ↦ (z - p) * g z)
  have h₂ : ContinuousAt (fun z ↦ (z - p) * g z) p :=
    (continuousAt_id.sub_const _).mul hg
  have h₀ := tendsto_nhds_unique h₁ (h₂.tendsto.mono_left nhdsWithin_le_nhds)
  have hz : analyticOrderNatAt f p = 0 := by simpa using h₀
  exact hf.analyticOrderAt_eq_zero.mp (by rw [← Nat.cast_analyticOrderNatAt h, hz]; simp)

/-- A logarithmic derivative that continues analytically through a
connected open set excludes zeros there. It suffices to identify the
continuation in a neighborhood of one nonzero value of the function. -/
theorem AnalyticOnNhd.ne_zero_of_logDeriv_eq [CharZero 𝕜] {U : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) {g : 𝕜 → 𝕜} (hg : AnalyticOnNhd 𝕜 g U)
    (ho : IsOpen U) (hc : IsPreconnected U) {a : 𝕜} (ha : a ∈ U) (hfa : f a ≠ 0)
    (he : _root_.logDeriv f =ᶠ[𝓝 a] g) (hp : p ∈ U) : f p ≠ 0 := by
  have heq : Set.EqOn (deriv f) (fun z ↦ g z * f z) U := by
    refine hf.deriv.eqOn_of_preconnected_of_eventuallyEq (hg.mul hf) hc ha ?_
    filter_upwards [he, (hf a ha).continuousAt.eventually_ne hfa] with z hz hne
    exact (div_eq_iff hne).mp hz
  have hord := hf.analyticOrderAt_ne_top_of_isPreconnected hc ha hp
    (by rw [(hf a ha).analyticOrderAt_eq_zero.mpr hfa]; simp)
  refine (hf p hp).ne_zero_of_logDeriv_eq hord (hg p hp).continuousAt ?_
  have hn := (hf p hp).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr hord)
  filter_upwards [hn, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hp)] with z hz hzU
  exact (div_eq_iff hz).mpr (heq hzU)
