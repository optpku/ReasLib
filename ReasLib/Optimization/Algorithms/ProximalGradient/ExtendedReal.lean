/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import ReasLib.Optimization.Proximal.NonconvexEReal
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Series.SummationByParts
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Sequences
@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → EReal} {L : NNReal}

/-- Forward-backward descent allows EReal constraints and a nonconvex nonsmooth term.
Only the two iterates are required to have finite values; the next value is deduced. -/
theorem is_l_smooth_on.proximal_gradient_descent_ereal
    (hf : is_l_smooth_on f univ L) {x y : E} {t r : ℝ} (ht : 0 < t)
    (hx : g x = (r : EReal)) (hy : g y ≠ ⊥)
    (hp : y ∈ prox[fun u => (t : EReal)*g u] (x-t • gradient f x)) :
    ∃ s : ℝ, g y = (s : EReal) ∧
      f y+s ≤ f x+r-(1/t-(L:ℝ))/2*‖y-x‖^2 := by
  have hm := hf.upper_bound convex_univ (mem_univ x) (mem_univ y)
  rw [(hf.1 x (mem_univ x)).hasGradientAt.hasFDerivAt.fderiv,toDual_apply_apply] at hm
  exact proximal_descent_of_quadratic_upper_model_ereal ht hx hy hp hm

/-- Finite values propagate along an EReal forward-backward orbit, with a real energy
estimate at every step. No global `toReal` relaxation of the objective is used. -/
theorem is_l_smooth_on.proximal_gradient_orbit_energy_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ}
    (ht : ∀ n, 0 < t n) (hinit : ∃ r : ℝ, g (z 0) = (r : EReal))
    (hbot : ∀ n, g (z n) ≠ ⊥)
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    ∃ r : ℕ → ℝ, (∀ n, g (z n) = (r n : EReal)) ∧
      ∀ n, f (z (n+1))+r (n+1) ≤ f (z n)+r n-
        (1/t n-(L:ℝ))/2*‖z (n+1)-z n‖^2 := by
  have hfinite : ∀ n, ∃ r : ℝ, g (z n) = (r : EReal) := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n hn =>
      obtain ⟨r,hr⟩ := hn
      obtain ⟨s,hs,_⟩ := hf.proximal_gradient_descent_ereal (ht n) hr (hbot (n+1)) (hp n)
      exact ⟨s,hs⟩
  choose r hr using hfinite
  refine ⟨r,hr,fun n => ?_⟩
  obtain ⟨s,hs,he⟩ := hf.proximal_gradient_descent_ereal (ht n) (hr n) (hbot (n+1)) (hp n)
  have heq : s = r (n+1) := EReal.coe_injective (hs.symm.trans (hr (n+1)))
  simpa only [heq] using he

/-- Projected gradient descent is an EReal forward-backward step, for an arbitrary
nonconvex feasible set. A projection supplies both feasibility and finite indicator value. -/
theorem is_l_smooth_on.projected_gradient_descent
    (hf : is_l_smooth_on f univ L) {C : Set E} {x y : E} {t : ℝ} (ht : 0 < t)
    (hx : x ∈ C) (hy : y ∈ P[C] (x-t • gradient f x)) :
    f y ≤ f x-(1/t-(L:ℝ))/2*‖y-x‖^2 := by
  have hyC := (mem_projection_mapping_iff.mp hy).1
  have hind : (fun u => (t : EReal)*extendedIndicator C u) = extendedIndicator C := by
    funext u
    by_cases hu : u ∈ C
    · simp [extendedIndicator_of_mem hu]
    · simp [extendedIndicator_of_not_mem hu,EReal.mul_top_of_pos (EReal.coe_pos.mpr ht)]
  have hp : y ∈ prox[fun u => (t : EReal)*extendedIndicator C u] (x-t • gradient f x) := by
    rw [hind,prox_extendedIndicator_eq_projection_mapping C ⟨x,hx⟩]
    exact hy
  obtain ⟨s,hs,he⟩ := hf.proximal_gradient_descent_ereal ht
    (by simpa using extendedIndicator_of_mem hx)
    (by simp [extendedIndicator_of_mem hyC]) hp
  have hs0 : s = 0 := by simpa [extendedIndicator_of_mem hyC] using hs.symm
  simpa [hs0] using he

/-- A nonconvex forward-backward step has an explicit Fréchet residual controlled by
its displacement. Positive steps suffice; no small-step or convexity condition is used. -/
theorem is_l_smooth_on.proximal_gradient_frechet_residual_ereal
    (hf : is_l_smooth_on f univ L) {x y : E} {t : ℝ} (ht : 0 < t)
    (hfinite : ∃ r : ℝ, g y = (r : EReal))
    (hp : y ∈ prox[fun u => (t : EReal)*g u] (x-t • gradient f x)) :
    toDualMap ℝ E (t⁻¹ • (x-y)+(gradient f y-gradient f x)) ∈
        frechetSubdifferential (fun u => g u+(f u : EReal)) y ∧
      ‖t⁻¹ • (x-y)+(gradient f y-gradient f x)‖ ≤
        (1/t+(L:ℝ))*‖y-x‖ := by
  refine ⟨proximal_frechet_residual_of_hasFDerivAt ht hfinite hp ?_,?_⟩
  · simpa only [toDual_apply_eq_toDualMap_apply] using
      (hf.1 y (mem_univ y)).hasGradientAt.hasFDerivAt
  · have hgrad := (is_l_smooth_on_iff_forall_norm_sub_le.mp hf).2 y (mem_univ y) x (mem_univ x)
    have h := norm_add_le (t⁻¹ • (x-y)) (gradient f y-gradient f x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),norm_sub_rev x y] at h
    rw [one_div]
    nlinarith

/-- Forward-backward outputs approaching the same finite LSC point as their inputs
have matching nonsmooth values. Steps need only be bounded away from zero;
no upper bound, small-step condition, convexity or full orbit is required. -/
theorem is_l_smooth_on.proximal_gradient_tendsto_value_of_tendsto_pair_ereal
    (hf : is_l_smooth_on f univ L) {x y : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 p))
    (hg : LowerSemicontinuousAt g p) (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, y n ∈ prox[fun u => (t n : EReal)*g u]
      (x n-t n • gradient f (x n))) :
    Tendsto (fun n => g (y n)) atTop (𝓝 (g p)) := by
  have hLip : LipschitzWith L (gradient f) :=
    lipschitzOnWith_univ.mp (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp hf).2
  have hgrad := (hLip.continuous.tendsto p).comp hx
  have hcenter : ∃ M : ℝ, ∀ᶠ n in atTop,
      ‖p-(x n-t n • gradient f (x n))‖ ≤ M*t n := by
    refine ⟨m⁻¹+(‖gradient f p‖+1),?_⟩
    have h₁ : ∀ᶠ n in atTop, ‖p-x n‖ < 1 := by
      have h : Tendsto (fun n => ‖p-x n‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)).sub hx).norm
      exact h.eventually (eventually_lt_nhds zero_lt_one)
    have h₂ := hgrad.norm.eventually (eventually_lt_nhds (lt_add_one ‖gradient f p‖))
    filter_upwards [h₁,h₂] with n hn hn'
    have htn : 0 < t n := lt_of_lt_of_le hm (ht n)
    have hscaled : 1 ≤ m⁻¹*t n := by
      simpa only [inv_mul_cancel₀ hm.ne'] using
        mul_le_mul_of_nonneg_left (ht n) (inv_nonneg.mpr hm.le)
    rw [show p-(x n-t n • gradient f (x n)) = (p-x n)+t n • gradient f (x n) by abel]
    have hh := norm_add_le (p-x n) (t n • gradient f (x n))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos htn] at hh
    have hgb : t n*‖gradient f (x n)‖ ≤ t n*(‖gradient f p‖+1) :=
      mul_le_mul_of_nonneg_left (by simpa only [Function.comp_apply] using hn'.le) htn.le
    nlinarith
  obtain ⟨M,hM⟩ := hcenter
  have hgv := tendsto_value_of_eventually_mem_prox_ereal hg hfinite hy
    (Eventually.of_forall (fun n => lt_of_lt_of_le hm (ht n))) hM (Eventually.of_forall hp)
  exact hgv

/-- Input and output sequences of forward-backward points approaching the same
point yield a value-attentive limiting-critical objective there. Neither sequence
needs to be an entire orbit, and no upper-step or small-step condition is used. -/
theorem is_l_smooth_on.proximal_gradient_critical_of_tendsto_pair_ereal
    (hf : is_l_smooth_on f univ L) {x y : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 p))
    (hg : LowerSemicontinuousAt g p) (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, y n ∈ prox[fun u => (t n : EReal)*g u]
      (x n-t n • gradient f (x n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  have hgv := hf.proximal_gradient_tendsto_value_of_tendsto_pair_ereal hm ht hx hy hg hfinite hp
  have hfv : Tendsto (fun n => (f (y n) : EReal)) atTop (𝓝 (f p : EReal)) :=
    EReal.tendsto_coe.mpr (((hf.1 p (mem_univ p)).continuousAt.tendsto).comp hy)
  have hadd : ContinuousAt (fun q : EReal × EReal => q.1+q.2) (g p,(f p : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have htotal := hadd.tendsto.comp (hgv.prodMk_nhds hfv)
  obtain ⟨r,hr⟩ := hfinite
  have htop : g p ≠ ⊤ := by rw [hr]; exact EReal.coe_ne_top _
  have hbot : g p ≠ ⊥ := by rw [hr]; exact EReal.coe_ne_bot _
  have hgood := (hgv.eventually (eventually_ne_nhds htop)).and
    (hgv.eventually (eventually_ne_nhds hbot))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  let v := fun n => (t (n+N))⁻¹ • (x (n+N)-y (n+N))+
    (gradient f (y (n+N))-gradient f (x (n+N)))
  have hres (n : ℕ) : toDualMap ℝ E (v n) ∈
      frechetSubdifferential (fun u => g u+(f u : EReal)) (y (n+N)) ∧
      ‖v n‖ ≤ (1/t (n+N)+(L:ℝ))*‖y (n+N)-x (n+N)‖ := by
    have hgfinite : ∃ s : ℝ, g (y (n+N)) = (s : EReal) :=
      ⟨(g (y (n+N))).toReal,(EReal.coe_toReal
        (hN (n+N) (by omega)).1 (hN (n+N) (by omega)).2).symm⟩
    exact hf.proximal_gradient_frechet_residual_ereal
      (lt_of_lt_of_le hm (ht (n+N))) hgfinite (hp (n+N))
  have hdelta : Tendsto (fun n => ‖y n-x n‖) atTop (𝓝 0) := by
    simpa using (hy.sub hx).norm
  have hv : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (hres n).2.trans ?_)
      (by simpa using ((tendsto_add_atTop_iff_nat N).mpr hdelta).const_mul (m⁻¹+(L:ℝ)))
    have hi : 1/t (n+N) ≤ m⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hm (ht (n+N))
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨r+f p,by dsimp only; rw [hr,←EReal.coe_add],fun n => y (n+N),
    (tendsto_add_atTop_iff_nat N).mpr hy,?_,fun n => toDualMap ℝ E (v n),?_,fun n => (hres n).1⟩
  · have h := (tendsto_add_atTop_iff_nat N).mpr htotal
    simpa only [Function.comp_def,hr,←EReal.coe_add] using h
  · simpa only [map_zero] using ((toDualMap ℝ E).continuous.tendsto (0:E)).comp hv

/-- A convergent forward-backward orbit has a limiting-critical EReal objective
limit when steps are bounded away from zero. No upper-step, convexity or KL
hypothesis is used. Finiteness and lower semicontinuity are needed only at the limit. -/
theorem is_l_smooth_on.proximal_gradient_critical_of_tendsto_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n) (hz : Tendsto z atTop (𝓝 p))
    (hg : LowerSemicontinuousAt g p) (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  exact hf.proximal_gradient_critical_of_tendsto_pair_ereal hm ht hz
    ((tendsto_add_atTop_iff_nat 1).mpr hz) hg hfinite hp

/-- Every finite-valued cluster point is limiting-critical when successive orbit
steps vanish. Full trajectory convergence, compactness and KL are not required. -/
theorem is_l_smooth_on.proximal_gradient_critical_of_mapClusterPt_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hstep : Tendsto (fun n => ‖z (n+1)-z n‖) atTop (𝓝 0))
    (hcluster : MapClusterPt p atTop z) (hg : LowerSemicontinuousAt g p)
    (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  obtain ⟨α,hα,hconv⟩ := hcluster.tendsto_subseq
  have hdiff : Tendsto (fun n => z (α n+1)-z (α n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr hstep).comp hα.tendsto_atTop
  have hnext : Tendsto (fun n => z (α n+1)) atTop (𝓝 p) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hdiff.add hconv
  exact hf.proximal_gradient_critical_of_tendsto_pair_ereal hm (fun n => ht (α n))
    hconv hnext hg hfinite (fun n => hp (α n))

/-- Uniformly small positive EReal forward-backward steps have finite real
energy representatives and a positive common quadratic decrease coefficient.
No lower energy bound, positive lower step bound, convexity or LSC is required. -/
theorem is_l_smooth_on.proximal_gradient_sufficient_descent_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {T : ℝ}
    (ht : ∀ n, 0 < t n) (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r:EReal)) (hbot : ∀ n, g (z n) ≠ ⊥)
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n:EReal)*g u]
      (z n-t n • gradient f (z n))) :
    ∃ (r : ℕ → ℝ) (μ : ℝ), (∀ n, g (z n) = (r n:EReal)) ∧ 0 < μ ∧
      ∀ n, μ*‖z (n+1)-z n‖^2 ≤
        (f (z n)+r n)-(f (z (n+1))+r (n+1)) := by
  obtain ⟨r,hr,he⟩ := hf.proximal_gradient_orbit_energy_ereal ht hinit hbot hp
  have hT : 0 < T := lt_of_lt_of_le (ht 0) (hupper 0)
  let μ := (1/T-(L:ℝ))/2
  have hμ : 0 < μ := by
    have hh : (L:ℝ) < 1/T := (lt_div_iff₀ hT).mpr (by nlinarith)
    dsimp [μ]
    linarith
  have hdescent (n : ℕ) : μ*‖z (n+1)-z n‖^2 ≤
      (f (z n)+r n)-(f (z (n+1))+r (n+1)) := by
    have hcoef := one_div_le_one_div_of_le (ht n) (hupper n)
    have hd := he n
    dsimp [μ]
    nlinarith [sq_nonneg ‖z (n+1)-z n‖]
  exact ⟨r,μ,hr,hμ,hdescent⟩

/-- A finite orbitwise lower bound and uniformly small positive variable steps
make EReal forward-backward displacements square summable. Only finite values
along the orbit are transported to real energies; no global `toReal` is used.
Neither a positive lower step bound nor convexity or lower semicontinuity is needed. -/
theorem is_l_smooth_on.proximal_gradient_summable_step_squares_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {T A : ℝ}
    (ht : ∀ n, 0 < t n) (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r : EReal))
    (hlower : ∀ n, (A : EReal) ≤ g (z n)+(f (z n) : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    Summable (fun n => ‖z (n+1)-z n‖^2) := by
  have hbot (n : ℕ) : g (z n) ≠ ⊥ := by
    intro he
    have h := hlower n
    rw [he, EReal.bot_add] at h
    exact EReal.coe_ne_bot A (le_bot_iff.mp h)
  obtain ⟨r,μ,hr,hμ,hdescent⟩ :=
    hf.proximal_gradient_sufficient_descent_ereal ht hupper hsmall hinit hbot hp
  have hbound (n : ℕ) : A ≤ f (z n)+r n := by
    have h := hlower n
    rw [hr n,← EReal.coe_add,EReal.coe_le_coe_iff] at h
    simpa only [add_comm] using h
  have hs := Real.summable_of_nonneg_of_le_sub hbound
    (fun n => mul_nonneg hμ.le (sq_nonneg ‖z (n+1)-z n‖)) hdescent
  exact (summable_mul_left_iff hμ.ne').mp hs

/-- With a finite lower energy bound and uniformly small bounded steps,
every given finite-valued LSC cluster point of an EReal forward-backward orbit
is limiting critical. Square summability supplies vanishing displacement;
cluster existence and full trajectory convergence are not asserted. -/
theorem is_l_smooth_on.proximal_gradient_critical_of_mapClusterPt_of_descent_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m T A : ℝ}
    (hm : 0 < m) (hlower_step : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r : EReal))
    (hlower : ∀ n, (A : EReal) ≤ g (z n)+(f (z n) : EReal))
    (hc : MapClusterPt p atTop z) (hg : LowerSemicontinuousAt g p)
    (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => g u+(f u : EReal)) p := by
  have hs := hf.proximal_gradient_summable_step_squares_ereal
    (fun n => lt_of_lt_of_le hm (hlower_step n)) hupper hsmall hinit hlower hp
  have hstep : Tendsto (fun n => ‖z (n+1)-z n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.sqrt
  exact hf.proximal_gradient_critical_of_mapClusterPt_ereal hm hlower_step hstep hc hg hfinite hp

/-- Positive forward-backward steps satisfying the non-strict per-step smoothness
bound give a finite limit of the EReal objective values, provided the initial
value is finite and the orbit has a finite real lower energy bound.
There is no positive lower-step, uniform strict-step, LSC or convexity assumption. -/
theorem is_l_smooth_on.proximal_gradient_exists_value_limit_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {A : ℝ}
    (ht : ∀ n, 0 < t n) (hstep : ∀ n, t n*(L:ℝ) ≤ 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r : EReal))
    (hlower : ∀ n, (A : EReal) ≤ g (z n)+(f (z n) : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    ∃ ℓ : ℝ, Tendsto (fun n => g (z n)+(f (z n) : EReal)) atTop (𝓝 (ℓ : EReal)) := by
  have hbot (n : ℕ) : g (z n) ≠ ⊥ := by
    intro he
    have h := hlower n
    rw [he,EReal.bot_add] at h
    exact EReal.coe_ne_bot A (le_bot_iff.mp h)
  obtain ⟨r,hr,he⟩ := hf.proximal_gradient_orbit_energy_ereal ht hinit hbot hp
  let V := fun n => f (z n)+r n
  have hbound (n : ℕ) : A ≤ V n := by
    have h := hlower n
    rw [hr n,←EReal.coe_add,EReal.coe_le_coe_iff] at h
    simpa only [V,add_comm] using h
  have hmono : Antitone V := antitone_nat_of_succ_le (fun n => by
    have hcoef : 0 ≤ (1/t n-(L:ℝ))/2 := by
      have hL : (L:ℝ) ≤ 1/t n := (le_div_iff₀ (ht n)).mpr (by nlinarith [hstep n])
      linarith
    have hnonneg := mul_nonneg hcoef (sq_nonneg ‖z (n+1)-z n‖)
    have h := he n
    dsimp [V]
    linarith)
  have hbdd : BddBelow (range V) := ⟨A,by rintro _ ⟨n,rfl⟩;exact hbound n⟩
  refine ⟨⨅ n, V n,?_⟩
  have hcoe := EReal.tendsto_coe.mpr (tendsto_atTop_ciInf hmono hbdd)
  simpa only [V,hr,←EReal.coe_add,add_comm] using hcoe

/-- At every given finite LSC cluster point of a sufficiently descending EReal
forward-backward orbit, the entire objective-value sequence converges to the value
at that same point. This identifies the finite energy limit without asserting
cluster existence, finite length or convergence of the iterates. -/
theorem is_l_smooth_on.proximal_gradient_tendsto_value_of_mapClusterPt_of_descent_ereal
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m T A : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r : EReal))
    (hlower : ∀ n, (A : EReal) ≤ g (z n)+(f (z n) : EReal))
    (hc : MapClusterPt p atTop z) (hg : LowerSemicontinuousAt g p)
    (hfinite : ∃ r : ℝ, g p = (r : EReal))
    (hp : ∀ n, z (n+1) ∈ prox[fun u => (t n : EReal)*g u]
      (z n-t n • gradient f (z n))) :
    Tendsto (fun n => g (z n)+(f (z n) : EReal)) atTop
      (𝓝 (g p+(f p : EReal))) := by
  have hpos (n : ℕ) : 0 < t n := lt_of_lt_of_le hm (ht n)
  have hperstep (n : ℕ) : t n*(L:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hupper n) L.coe_nonneg).trans hsmall.le
  obtain ⟨ℓ,hvalue⟩ := hf.proximal_gradient_exists_value_limit_ereal hpos hperstep hinit hlower hp
  have hs := hf.proximal_gradient_summable_step_squares_ereal hpos hupper hsmall hinit hlower hp
  have hstep : Tendsto (fun n => ‖z (n+1)-z n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.sqrt
  obtain ⟨α,hα,hconv⟩ := hc.tendsto_subseq
  have hdiff : Tendsto (fun n => z (α n+1)-z (α n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr hstep).comp hα.tendsto_atTop
  have hnext : Tendsto (fun n => z (α n+1)) atTop (𝓝 p) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hdiff.add hconv
  have hgv := hf.proximal_gradient_tendsto_value_of_tendsto_pair_ereal hm (fun n => ht (α n))
    hconv hnext hg hfinite (fun n => hp (α n))
  have hfv : Tendsto (fun n => (f (z (α n+1)) : EReal)) atTop (𝓝 (f p : EReal)) :=
    EReal.tendsto_coe.mpr (((hf.1 p (mem_univ p)).continuousAt.tendsto).comp hnext)
  have hadd : ContinuousAt (fun q : EReal × EReal => q.1+q.2) (g p,(f p : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hsubvalue := hadd.tendsto.comp (hgv.prodMk_nhds hfv)
  have hsubenergy := hvalue.comp (tendsto_atTop_mono (fun n => Nat.le_succ (α n)) hα.tendsto_atTop)
  have heq : (ℓ:EReal) = g p+(f p:EReal) := tendsto_nhds_unique hsubenergy hsubvalue
  simpa only [heq] using hvalue
