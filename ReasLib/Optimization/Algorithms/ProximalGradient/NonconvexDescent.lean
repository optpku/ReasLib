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

/-!
# Descent of nonconvex forward–backward steps

For a smooth real term and an extended-real penalty, the quadratic
upper bound on the smooth term gives a one-step energy inequality
with coefficient `(1 / t - L) / 2` on the squared displacement. A
finite initial penalty value propagates along the orbit when the
penalty avoids negative infinity there.

Uniformly small positive steps and a finite lower energy bound give
square-summable displacements. Taking the penalty to be a set
indicator gives the corresponding one-step estimate for projected
gradient on a possibly nonconvex feasible set.
-/

@[expose] public section

noncomputable section

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → EReal} {L : NNReal}

theorem is_l_smooth_on.proximal_gradient_descent_ereal
    (hf : is_l_smooth_on f univ L) {x y : E} {t r : ℝ} (ht : 0 < t)
    (hx : g x = (r : EReal)) (hy : g y ≠ ⊥)
    (hp : y ∈ prox[fun u => (t : EReal)*g u] (x-t • gradient f x)) :
    ∃ s : ℝ, g y = (s : EReal) ∧
      f y+s ≤ f x+r-(1/t-(L:ℝ))/2*‖y-x‖^2 := by
  have hm := hf.upper_bound convex_univ (mem_univ x) (mem_univ y)
  rw [(hf.1 x (mem_univ x)).hasGradientAt.hasFDerivAt.fderiv,toDual_apply_apply] at hm
  exact proximal_descent_of_quadratic_upper_model_ereal ht hx hy hp hm

/- Finite values propagate along an EReal forward-backward orbit, with a real energy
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

/- Projected gradient descent is an EReal forward-backward step, for an arbitrary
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
    (by simpa using! extendedIndicator_of_mem hx)
    (by simp [extendedIndicator_of_mem hyC]) hp
  have hs0 : s = 0 := by simpa [extendedIndicator_of_mem hyC] using hs.symm
  simpa [hs0] using he

/- A nonconvex forward-backward step has an explicit Fréchet residual controlled by
its displacement. Positive steps suffice; no small-step or convexity condition is used. -/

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

/- A finite orbitwise lower bound and uniformly small positive variable steps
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

/- With a finite lower energy bound and uniformly small bounded steps,
every given finite-valued LSC cluster point of an EReal forward-backward orbit
is limiting critical. Square summability supplies vanishing displacement;
cluster existence and full trajectory convergence are not asserted. -/

end
