/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import ReasLib.Optimization.Proximal.RealValued.Nonconvex
public import ReasLib.Analysis.Calculus.NormalCone
public import ReasLib.Optimization.Proximal.Indicator
import Mathlib.Tactic

/-!
# Nonconvex proximal mappings for extended-real functions

At a point where an extended-real-valued function is finite, proximal
minimality is equivalent to a global quadratic lower support inequality.
This yields a Fréchet subgradient from the proximal residual and a Fréchet
normal from the residual of a metric projection. The same comparison gives
forward–backward descent under a quadratic upper model. For convergent
proximal points, lower semicontinuity at a finite limit and a bound on center
distance divided by step size give convergence of the objective values.
-/

@[expose] public section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact quadratic support at a finite proximal minimizer, without convexity. -/
theorem mem_prox_iff_quadratic_support {f : E → EReal} {a x : E} {r : ℝ}
    (hx : f x = (r : EReal)) :
    x ∈ prox[f] a ↔ ∀ y,
      ((r + inner ℝ (a-x) (y-x) - ‖y-x‖^2/2 : ℝ) : EReal) ≤ f y := by
  rw [mem_proximal_mapping_iff,isMinOn_univ_iff]
  have hid (y : E) :
      r + inner ℝ (a-x) (y-x) - ‖y-x‖^2/2 + (1/2)*‖y-a‖^2 =
        r + (1/2)*‖x-a‖^2 := by
    rw [show y-a = (y-x)+(x-a) by abel, norm_add_sq_real,
      show a-x = -(x-a) by abel, inner_neg_left, real_inner_comm (x-a) (y-x)]
    ring
  constructor
  · intro h y
    have hh := h y
    rw [proximal_objective_apply,proximal_objective_apply,hx,←EReal.coe_add] at hh
    apply ((EReal.addLECancellable_coe ((1/2)*‖y-a‖^2)).add_le_add_iff_right).mp
    simpa only [←EReal.coe_add,hid] using hh
  · intro h y
    have hh := add_le_add (h y) (le_refl (((1/2)*‖y-a‖^2 : ℝ) : EReal))
    simpa only [proximal_objective_apply,hx,←EReal.coe_add,hid] using hh

/-- A finite-valued EReal proximal minimizer has the expected Fréchet subgradient.
This remains valid for nonconvex constrained objectives and incomplete spaces. -/
theorem sub_mem_frechetSubdifferential_of_mem_prox {f : E → EReal} {a x : E}
    (hx : ∃ r : ℝ, f x = (r : EReal)) (hp : x ∈ prox[f] a) :
    toDualMap ℝ E (a-x) ∈ frechetSubdifferential f x := by
  obtain ⟨r,hr⟩ := hx
  refine ⟨r,hr,fun ε hε => ?_⟩
  have hs := (mem_prox_iff_quadratic_support hr).mp hp
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < 2*ε)] with y hy
  have hy : ‖y-x‖ < 2*ε := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
  apply le_trans (EReal.coe_le_coe_iff.mpr ?_) (hs y)
  simp only [toDualMap_apply_apply]
  nlinarith [norm_nonneg (y-x)]

omit [InnerProductSpace ℝ E] in
/-- A finite competitor excludes positive infinity at a proximal minimizer.
The separate no-bottom assumption is local to the minimizer. -/
theorem finite_value_of_mem_prox {f : E → EReal} {a x y : E} {r : ℝ}
    (hp : x ∈ prox[f] a) (hy : f y = (r : EReal)) (hx : f x ≠ ⊥) :
    ∃ s : ℝ, f x = (s : EReal) := by
  have htop : f x ≠ ⊤ := by
    intro he
    have hc : proximal_objective f a x ≤ proximal_objective f a y :=
      (mem_proximal_mapping_iff.mp hp) (mem_univ y)
    simp only [proximal_objective_apply,he,hy,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),←EReal.coe_add] at hc
    exact EReal.coe_ne_top _ (top_le_iff.mp hc)
  exact ⟨(f x).toReal,(EReal.coe_toReal htop hx).symm⟩

/-- EReal forward-backward descent with a finite current value and no bottom at the
next point. Infinite values away from these two points encode constraints. -/
theorem proximal_descent_of_quadratic_upper_model_ereal
    {f : E → ℝ} {g : E → EReal} {x xNext v : E} {t L r : ℝ} (ht : 0 < t)
    (hx : g x = (r : EReal)) (hnext : g xNext ≠ ⊥)
    (hprox : xNext ∈ prox[fun y => (t : EReal)*g y] (x-t • v))
    (hmodel : f xNext ≤ f x + inner ℝ v (xNext-x) + L/2*‖xNext-x‖^2) :
    ∃ s : ℝ, g xNext = (s : EReal) ∧
      f xNext+s ≤ f x+r-(1/t-L)/2*‖xNext-x‖^2 := by
  have htE : (0 : EReal) < (t : EReal) := EReal.coe_pos.mpr ht
  have hb : (t : EReal)*g xNext ≠ ⊥ := by
    exact (EReal.mul_ne_bot _ _).mpr
      ⟨Or.inl (EReal.coe_ne_bot _),Or.inr hnext,Or.inl (EReal.coe_ne_top _),
        Or.inl (EReal.coe_nonneg.mpr ht.le)⟩
  obtain ⟨q,hq⟩ := finite_value_of_mem_prox (y := x) (r := t*r) hprox
    (by rw [hx,←EReal.coe_mul]) hb
  have htop : g xNext ≠ ⊤ := by
    intro he
    rw [he,EReal.mul_top_of_pos htE] at hq
    exact EReal.coe_ne_top q hq.symm
  let s := (g xNext).toReal
  have hs : g xNext = (s : EReal) := (EReal.coe_toReal htop hnext).symm
  refine ⟨s,hs,?_⟩
  have hc : proximal_objective (fun y => (t : EReal)*g y) (x-t • v) xNext ≤
      proximal_objective (fun y => (t : EReal)*g y) (x-t • v) x :=
    (mem_proximal_mapping_iff.mp hprox) (mem_univ x)
  simp only [proximal_objective_apply,hs,hx,←EReal.coe_mul,←EReal.coe_add,
    EReal.coe_le_coe_iff] at hc
  rw [show x-(x-t • v) = t • v by abel,
    show xNext-(x-t • v) = (xNext-x)+t • v by abel,
    norm_add_sq_real,real_inner_smul_right] at hc
  have he : t*(‖xNext-x‖^2/(2*t)) = ‖xNext-x‖^2/2 := by field_simp
  have hh : s + ‖xNext-x‖^2/(2*t)+inner ℝ (xNext-x) v ≤ r := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    nlinarith [hc]
  rw [real_inner_comm] at hh
  have he₂ : (1/t-L)/2*‖xNext-x‖^2 = ‖xNext-x‖^2/(2*t)-L/2*‖xNext-x‖^2 := by ring
  rw [he₂]
  linarith

/-- Projection residuals are local normals even for nonconvex sets. -/
theorem sub_mem_frechetNormalCone_of_mem_projection {C : Set E} {a x : E}
    (hp : x ∈ P[C] a) : toDualMap ℝ E (a-x) ∈ frechetNormalCone C x := by
  have hx := (mem_projection_mapping_iff.mp hp).1
  have hn : C.Nonempty := ⟨x,hx⟩
  apply sub_mem_frechetSubdifferential_of_mem_prox
    ⟨0,by simpa using extendedIndicator_of_mem hx⟩
  rwa [prox_extendedIndicator_eq_projection_mapping C hn a]

/-- A forward-backward point gives a Fréchet residual using a supplied derivative.
Only the smooth derivative at the new point is needed; no completeness, convexity,
lower semicontinuity or small-step condition is imposed. -/
theorem proximal_frechet_residual_of_hasFDerivAt {f : E → ℝ} {g : E → EReal}
    {x y v w : E} {t : ℝ} (ht : 0 < t) (hfinite : ∃ r : ℝ, g y = (r : EReal))
    (hp : y ∈ prox[fun u => (t : EReal)*g u] (x-t • v))
    (hf : HasFDerivAt f (toDualMap ℝ E w) y) :
    toDualMap ℝ E (t⁻¹ • (x-y)+(w-v)) ∈
      frechetSubdifferential (fun u => g u+(f u : EReal)) y := by
  obtain ⟨r,hr⟩ := hfinite
  have hs := sub_mem_frechetSubdifferential_of_mem_prox
    ⟨t*r,by rw [hr,←EReal.coe_mul]⟩ hp
  have hg := (mem_frechetSubdifferential_pos_mul_iff ht).mp hs
  apply hf.mem_frechetSubdifferential_add_real_iff.mpr
  convert hg using 1
  rw [←map_sub,←map_smul]
  congr 1
  rw [show x-t • v-y = (x-y)-t • v by abel]
  simp only [smul_sub,inv_smul_smul₀ ht.ne']
  abel

/-- EReal proximal values converge at a finite lower-semicontinuous limit under a
normalized centre bound. Neither steps nor centres need converge, and no global
finite-value or no-bottom hypothesis is imposed on the objective. -/
theorem tendsto_value_of_eventually_mem_prox_ereal
    {ι X : Type*} [NormedAddCommGroup X] {l : Filter ι} {F : X → EReal}
    {x a : ι → X} {t : ι → ℝ} {p : X} {M : ℝ}
    (hf : LowerSemicontinuousAt F p) (hfinite : ∃ r : ℝ, F p = (r : EReal))
    (hx : Tendsto x l (𝓝 p)) (ht : ∀ᶠ n in l, 0 < t n)
    (ha : ∀ᶠ n in l, ‖p-a n‖ ≤ M*t n)
    (hp : ∀ᶠ n in l, x n ∈ prox[fun u => (t n : EReal)*F u] (a n)) :
    Tendsto (fun n => F (x n)) l (𝓝 (F p)) := by
  obtain ⟨r,hr⟩ := hfinite
  have hu : ∀ᶠ n in l, F (x n) ≤ ((r+M*‖x n-p‖ : ℝ) : EReal) := by
    filter_upwards [ht,ha,hp] with n htn han hpn
    by_cases hbot : F (x n) = ⊥
    · simp only [hbot,bot_le]
    have hscaled : (t n : EReal)*F (x n) ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),Or.inr hbot,
        Or.inl (EReal.coe_ne_top _),Or.inl (EReal.coe_nonneg.mpr htn.le)⟩
    obtain ⟨v,hv⟩ := finite_value_of_mem_prox (y := p) (r := t n*r) hpn
      (by rw [hr,←EReal.coe_mul]) hscaled
    have htop : F (x n) ≠ ⊤ := by
      intro he
      rw [he,EReal.mul_top_of_pos (EReal.coe_pos.mpr htn)] at hv
      exact EReal.coe_ne_top v hv.symm
    let s : ℝ := (F (x n)).toReal
    have hs : F (x n) = (s : EReal) := (EReal.coe_toReal htop hbot).symm
    have hc : proximal_objective (fun u => (t n : EReal)*F u) (a n) (x n) ≤
        proximal_objective (fun u => (t n : EReal)*F u) (a n) p :=
      mem_proximal_mapping_iff.mp hpn (mem_univ p)
    simp only [proximal_objective_apply,hs,hr,←EReal.coe_mul,←EReal.coe_add,
      EReal.coe_le_coe_iff] at hc
    have htri : ‖p-a n‖-‖x n-a n‖ ≤ ‖x n-p‖ := by
      have h : ‖p-a n‖ ≤ ‖p-x n‖+‖x n-a n‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (p-x n) (x n-a n)
      rw [norm_sub_rev p (x n)] at h
      linarith
    have hh₁ := mul_le_mul_of_nonneg_left htri (norm_nonneg (p-a n))
    have hh₂ := mul_le_mul_of_nonneg_right han (norm_nonneg (x n-p))
    have hh : t n*(s-r) ≤ t n*(M*‖x n-p‖) := by
      nlinarith [sq_nonneg (‖p-a n‖-‖x n-a n‖)]
    rw [hs,EReal.coe_le_coe_iff]
    have h := (mul_le_mul_iff_of_pos_left htn).mp hh
    linarith
  have hq : Tendsto (fun n => r+M*‖x n-p‖) l (𝓝 r) := by
    simpa using tendsto_const_nhds.add (((hx.sub_const p).norm).const_mul M)
  have hqu : Tendsto (fun n => ((r+M*‖x n-p‖ : ℝ) : EReal)) l (𝓝 (F p)) := by
    rw [hr]
    exact EReal.tendsto_coe.mpr hq
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact hx (hf b hb)
  · intro b hb
    filter_upwards [hu,hqu.eventually (eventually_lt_nhds hb)] with n hn hm
    exact hn.trans_lt hm
