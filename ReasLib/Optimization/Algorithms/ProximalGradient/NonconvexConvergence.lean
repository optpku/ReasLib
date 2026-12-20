/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Proximal.NonconvexEReal
public import ReasLib.Optimization.Algorithms.ProximalGradient.NonconvexDescent

/-!
# Objective limits for nonconvex proximal gradient

For an extended-real penalty and a smooth real-valued term, a forward–backward orbit
with finite initial objective, objective values bounded below, and admissible step
sizes has a finite objective limit. Lower semicontinuity and proximal minimality
identify the penalty value at a common limit of the input and output sequences.

When the step sizes are uniformly bounded away from zero and below the smoothness
threshold, this comparison identifies the full objective limit with the value at
any cluster point where the penalty is finite and lower semicontinuous.
-/

@[expose] public section

noncomputable section

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → EReal} {L : NNReal}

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

/- Input and output sequences of forward-backward points approaching the same
point yield a value-attentive limiting-critical objective there. Neither sequence
needs to be an entire orbit, and no upper-step or small-step condition is used. -/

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

/- At every given finite LSC cluster point of a sufficiently descending EReal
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

end
