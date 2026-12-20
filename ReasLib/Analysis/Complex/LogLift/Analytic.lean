/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.LogLift
public import ReasLib.Analysis.Meromorphic.FiniteZeros
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic logarithms and roots

The continuous lift of a holomorphic function through the exponential
map is holomorphic. Thus one topological lift gives analytic powers
of every order, with the branch fixed by one value. Conversely a finite
positive zero order obstructs roots of sufficiently large degree.
-/

public section

open Complex Filter Set Topology

variable {U : Set ℂ} {f g : ℂ → ℂ} {x y : ℂ}

/-- A continuous logarithm near a point is analytic there when its
exponential is analytic. -/
theorem AnalyticAt.log_lift (hf : AnalyticAt ℂ f x) (hg : ContinuousAt g x)
    (he : ∀ᶠ z in 𝓝 x, exp (g z) = f z) : AnalyticAt ℂ g x := by
  have hn : f x ≠ 0 := he.self_of_nhds ▸ exp_ne_zero _
  have ha : AnalyticAt ℂ (fun z ↦ Complex.log (f z / f x) + g x) x :=
    (hf.div_const.clog (by simp [hn])).add analyticAt_const
  refine ha.congr ?_
  have hi : ContinuousAt (fun z ↦ (g z - g x).im) x :=
    continuous_im.continuousAt.comp (hg.sub (continuousAt_const (y := g x)))
  have hmem : (g x - g x).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
  filter_upwards [he, hi (isOpen_Ioo.mem_nhds hmem)] with z hz h
  rw [← hz, ← he.self_of_nhds, ← exp_sub, log_exp h.1 h.2.le, sub_add_cancel]

/-- A local analytic logarithm differentiates to the logarithmic derivative. -/
theorem AnalyticAt.hasDerivAt_log_lift (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, exp (g z) = f z) : HasDerivAt g (logDeriv f x) x := by
  have hd := hg.differentiableAt.hasDerivAt
  have h := hd.cexp.congr_of_eventuallyEq (EventuallyEq.symm he)
  rw [logDeriv_apply, h.deriv, ← he.self_of_nhds, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  exact hd

/-- On a simply connected open set a nonvanishing analytic function has
a logarithm with any prescribed initial value compatible with exp. -/
theorem AnalyticOnNhd.exists_log (hf : AnalyticOnNhd ℂ f U) (ho : IsOpen U)
    [SimplyConnectedSpace U] (hn : ∀ z ∈ U, f z ≠ 0) (hx : x ∈ U) (hy : exp y = f x) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g x = y ∧ ∀ z ∈ U, exp (g z) = f z := by
  classical
  let _ := ho.locallyPathConnectedSpace
  obtain ⟨l, ⟨h₀, h⟩, _⟩ := existsUnique_continuous_log_lift hf.continuousOn.domRestrict
    (fun z ↦ hn _ z.property) ⟨x, hx⟩ y hy
  let g := fun z ↦ if h : z ∈ U then l ⟨z, h⟩ else 0
  have hc : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict g = l := funext fun z ↦ dite_eq_left z.property
    exact he.symm ▸ l.continuous
  have he (z) (hz : z ∈ U) : exp (g z) = f z := by
    rw [show g z = l ⟨z, hz⟩ from dite_eq_left hz]
    exact h ⟨z, hz⟩
  refine ⟨g, ?_, (dite_eq_left hx).trans h₀, he⟩
  intro z hz
  exact (hf z hz).log_lift (hc.continuousAt (ho.mem_nhds hz))
    (eventually_of_mem (ho.mem_nhds hz) he)

/-- A normalized logarithm gives a single primitive of f'/f, even on
unbounded domains. -/
theorem AnalyticOnNhd.exists_logDeriv_primitive (hf : AnalyticOnNhd ℂ f U) (ho : IsOpen U)
    [SimplyConnectedSpace U] (hn : ∀ z ∈ U, f z ≠ 0) (hx : x ∈ U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g x = 0 ∧
      ∀ z ∈ U, HasDerivAt g (logDeriv f z) z ∧ exp (g z) = f z / f x := by
  obtain ⟨g, hg, _, he⟩ := hf.exists_log ho hn hx (exp_log (hn x hx))
  refine ⟨fun z ↦ g z - g x, fun z hz ↦ (hg z hz).sub analyticAt_const, sub_self _, ?_⟩
  intro z hz
  exact ⟨((hg z hz).hasDerivAt_log_lift (eventually_of_mem (ho.mem_nhds hz) he)).sub_const _,
    by rw [exp_sub, he z hz, he x hx]⟩

/-- A holomorphic root is obtained from one logarithm on the whole set. -/
theorem AnalyticOnNhd.exists_root (hf : AnalyticOnNhd ℂ f U) (ho : IsOpen U)
    [SimplyConnectedSpace U] (hn : ∀ z ∈ U, f z ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticOnNhd ℂ r U ∧ ∀ z ∈ U, r z ^ m = f z := by
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  obtain ⟨g, hg, _, he⟩ := hf.exists_log ho hn x.property (exp_log (hn x x.property))
  refine ⟨fun z ↦ exp (g z / (m : ℂ)), fun z hz ↦ (hg z hz).div_const.cexp, ?_⟩
  intro z hz
  rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm), he z hz]

/-- The local form needs only the germ of f at x. -/
theorem AnalyticAt.exists_root (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r x ∧ r x ≠ 0 ∧ ∀ᶠ z in 𝓝 x, r z ^ m = f z := by
  obtain ⟨R, hR, h⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and
    (hf.continuousAt.eventually_ne hn))
  have hx := Metric.mem_ball_self (x := x) hR
  have ha : AnalyticOnNhd ℂ f (Metric.ball x R) := fun _ hz ↦ (h hz).1
  let _ := (convex_ball x R).contractibleSpace ⟨x, hx⟩
  obtain ⟨r, hr, he⟩ := ha.exists_root Metric.isOpen_ball (fun _ hz ↦ (h hz).2) hm
  exact ⟨r, hr x hx, fun h₀ ↦ hn (by rw [← he x hx, h₀, zero_pow hm]),
    eventually_of_mem (Metric.ball_mem_nhds x hR) he⟩

/-- Analytic roots of unbounded degree on a connected domain force
nonvanishing, provided the function is not identically zero. -/
theorem AnalyticOnNhd.nonvanishing_of_frequently_pow
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {S : Set 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : AnalyticOnNhd 𝕜 f S) (ho : IsOpen S) (hs : IsPreconnected S)
    (hx : x ∈ S) (hn : f x ≠ 0)
    (h : ∃ᶠ m : ℕ in atTop, ∃ r : 𝕜 → 𝕜, AnalyticOnNhd 𝕜 r S ∧ ∀ z ∈ S, r z ^ m = f z) :
    ∀ z ∈ S, f z ≠ 0 := by
  intro z hz h₀
  have hfin := hf.analyticOrderAt_ne_top_of_isPreconnected hs hx hz
    (by rw [(hf x hx).analyticOrderAt_eq_zero.mpr hn]; simp)
  have hp : 1 ≤ analyticOrderNatAt f z := (hf z hz).one_le_analyticOrderAt_toNat h₀ hfin
  obtain ⟨m, ⟨r, hr, he⟩, hm⟩ := (h.and_eventually
    (eventually_gt_atTop (analyticOrderNatAt f z))).exists
  have hpow : r ^ m =ᶠ[𝓝 z] f := eventually_of_mem (ho.mem_nhds hz) he
  have hd : m ∣ analyticOrderNatAt f z := by
    rw [analyticOrderNatAt, ← analyticOrderAt_congr hpow, ← analyticOrderNatAt,
      analyticOrderNatAt_pow (hr z hz), smul_eq_mul]
    exact dvd_mul_right _ _
  exact hm.not_ge (Nat.le_of_dvd hp hd)
