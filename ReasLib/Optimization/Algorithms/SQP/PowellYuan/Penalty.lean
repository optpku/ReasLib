/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.SQP.PowellYuan
import Mathlib.Tactic.Linarith

/-!
# Restarting a Powell–Yuan run after finitely many penalty changes

A live stage either keeps the incoming penalty on all executed trials,
or raises the accepted penalty by at least a fixed amount. If increases
are allowed only below a fixed threshold, there can be only finitely
many of them. No bound is imposed on the size of the last increase.
-/

@[expose] public section

noncomputable section

variable {n me mi m : ℕ}

namespace PowellYuanMethod

variable (p : PowellYuanMethod n me mi)

/-- Discard the first `N` stages. The new initial state includes the
penalty actually carried into the next stage. -/
def tail (N : ℕ) (hp : 0 < p.sigmaStart (N + 1)) : PowellYuanMethod n me mi where
  beta₁ := p.beta₁
  beta₂ := p.beta₂
  μ := p.μ
  tolerance := p.tolerance
  initialPoint := p.iterate (N + 1)
  initialSigma := p.sigmaStart (N + 1)
  initialHessianApproximation := p.hessianApproximation (N + 1)
  iterate k := p.iterate (N+k)
  searchDirection k := p.searchDirection (N+k)
  acceptedInnerIndex k := p.acceptedInnerIndex (N+k)
  beta k := p.beta (N+k)
  sigmaStart k := p.sigmaStart (N+k)
  sigma k := p.sigma (N+k)
  phi k := p.phi (N+k)
  phiDerivAtZero k := p.phiDerivAtZero (N+k)
  phiHasDerivAtZero k := p.phiHasDerivAtZero (N+k)
  sqpSubproblem k := p.sqpSubproblem (N+k)
  sigmaCondition k := p.sigmaCondition (N+k)
  hessianApproximation k := p.hessianApproximation (N+k)
  hessianUpdateRule k := p.hessianUpdateRule (N+k)
  beta₁_mem := p.beta₁_mem
  beta₂_mem := p.beta₂_mem
  mu_mem := p.mu_mem
  initialSigma_pos := hp
  tolerance_nonneg := p.tolerance_nonneg
  iterate_one := rfl
  sigmaStart_one := rfl
  hessianApproximation_one := rfl
  direction_solution k hk := p.direction_solution (N+k) (by omega)
  stop_or_step k hk := p.stop_or_step (N+k) (by omega)

/-- A positive stage with no stopping event up to and including this stage. -/
def Live (k : ℕ) : Prop := 1 ≤ k ∧ ∀ i, 1 ≤ i → i ≤ k → ¬ p.terminatedAt i

/-- On each live trial the penalty is positive. If the stage changes the
penalty, the update can only be triggered below `cutoff` and must give a
net increase of at least `jump`. -/
structure PenaltyPolicy (jump cutoff : ℝ) : Prop where
  jump_pos : 0 < jump
  positive : ∀ k, p.Live k → ∀ i, i ≤ p.acceptedInnerIndex k → 0 < p.sigma k i
  update : ∀ k, p.Live k →
    (∀ i, i ≤ p.acceptedInnerIndex k → p.sigma k i = p.sigmaStart k) ∨
      p.sigmaStart k < cutoff ∧ p.sigmaStart k + jump ≤ p.acceptedPenaltyParameter k


/-- The penalty-free part `a` of a trial derivative is held fixed when
testing a new coefficient `s`. The scalar `q` is the Hessian quadratic
form, and `c` the norm of the equality residual. -/
def slopeTest (q c a s : ℝ) : Prop :=
  a - s * c^2 ≤ -(1/2 * (q + s * c^2)) ∧
    -(1/2 * (q + s * c^2)) ≤ -(1/4 * s * c^2)

/-- A uniform curvature bound modulo constraint error, together with a
bilinear bound on the multiplier error, gives a computable threshold. -/
theorem slopeTest_of_large {q d c a s α K H : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (hq : α * d^2 - K * c^2 ≤ q) (ha : a ≤ -q + H * d * c)
    (hs : 2 * K + H^2 / α ≤ s) : slopeTest q c a s := by
  have hk := mul_nonneg hK (sq_nonneg c)
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg c)
  have hY : 2 * H * d * c ≤ α * d^2 + H^2 / α * c^2 := by
    apply (mul_le_mul_iff_right₀ hα).mp
    rw [mul_add α, ← mul_assoc α (H^2 / α), mul_div_cancel₀ _ hα.ne']
    linarith only [sq_nonneg (α * d - H * c)]
  constructor
  · linarith only [ht,hk,hq,ha,hY]
  · linarith only [ht,hq,mul_nonneg hα.le (sq_nonneg d),
      mul_nonneg (div_nonneg (sq_nonneg H) hα.le) (sq_nonneg c)]

/-- Increase the penalty only if the incoming value would fail a slope
test at an executed trial. The increase need not be made at the first
trial and its size is not bounded above. -/
structure IncreaseOnFailure (jump : ℝ) (q c : ℕ → ℝ) (a : ℕ → ℕ → ℝ) : Prop where
  jump_pos : 0 < jump
  positive : ∀ k, p.Live k → ∀ i, i ≤ p.acceptedInnerIndex k → 0 < p.sigma k i
  change : ∀ k, p.Live k →
    (∀ i, i ≤ p.acceptedInnerIndex k → p.sigma k i = p.sigmaStart k) ∨
      p.sigmaStart k + jump ≤ p.acceptedPenaltyParameter k ∧
        ∃ i, i ≤ p.acceptedInnerIndex k ∧ ¬slopeTest (q k) (c k) (a k i) (p.sigmaStart k)

theorem policy_of_slope_test {jump α K H : ℝ} {q c d : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (hr : p.IncreaseOnFailure jump q c a) (hα : 0 < α) (hK : 0 ≤ K)
    (hq : ∀ k, p.Live k → α * (d k)^2 - K * (c k)^2 ≤ q k)
    (ha : ∀ k, p.Live k → ∀ i, i ≤ p.acceptedInnerIndex k →
      a k i ≤ -q k + H * d k * c k) : p.PenaltyPolicy jump (2 * K + H^2 / α) := by
  refine ⟨hr.jump_pos, hr.positive, fun k hk => ?_⟩
  rcases hr.change k hk with h | ⟨hin,i,hi,hfail⟩
  · exact Or.inl h
  exact Or.inr ⟨lt_of_not_ge (fun hs =>
    hfail (slopeTest_of_large hα hK (hq k hk) (ha k hk i hi) hs)), hin⟩

/-- A bounded nondecreasing penalty with a fixed positive gap at every
change is a second sufficient policy. -/
theorem policy_of_bounded {jump B : ℝ} (hj : 0 < jump)
    (hpos : ∀ k, p.Live k → ∀ i, i ≤ p.acceptedInnerIndex k → 0 < p.sigma k i)
    (hb : ∀ k, p.Live k → p.acceptedPenaltyParameter k ≤ B)
    (hup : ∀ k, p.Live k →
      (∀ i, i ≤ p.acceptedInnerIndex k → p.sigma k i = p.sigmaStart k) ∨
      p.sigmaStart k + jump ≤ p.acceptedPenaltyParameter k) :
    p.PenaltyPolicy jump B := by
  refine ⟨hj,hpos,fun k hk => ?_⟩
  exact (hup k hk).imp_right fun h => ⟨by linarith only [hb k hk,h,hj], h⟩

theorem start_pos_before_stop
    {jump cutoff : ℝ} (hr : p.PenaltyPolicy jump cutoff) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ i → i < k → ¬ p.terminatedAt i) :
    0 < p.sigmaStart k := by
  rcases k with _|k
  · omega
  rcases k with _|j
  · rw [p.sigmaStart_one]
    exact p.initialSigma_pos
  have hl : p.Live (j+1) := ⟨by omega, fun i hi he => h i hi (by omega)⟩
  rw [p.sigmaStart_succ_eq_sigma hl.1 (hl.2 _ hl.1 le_rfl)]
  exact hr.positive _ hl _ le_rfl

private theorem threshold_stabilizes {x : ℕ → ℝ} {jump cutoff : ℝ} (hj : 0 < jump)
    (hu : ∀ k : ℕ, x (k+1) = x k ∨ x k < cutoff ∧ x k + jump ≤ x (k+1)) :
    ∃ N, ∀ k, N ≤ k → x k = x N := by
  have hm : Monotone x := monotone_nat_of_le_succ fun k => by
    rcases hu k with h|h
    · exact h.ge
    · linarith [h.2]
  by_cases h : ∃ k, cutoff ≤ x k
  · obtain ⟨N,hN⟩ := h
    refine ⟨N, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact ((hu k).resolve_right (fun h => h.1.not_ge (hN.trans (hm hk)))).trans ih
  push Not at h
  have hb : BddAbove (Set.range x) := ⟨cutoff, by rintro _ ⟨k,rfl⟩; exact (h k).le⟩
  let b := sSup (Set.range x)
  obtain ⟨_, ⟨N,rfl⟩, hN⟩ := exists_lt_of_lt_csSup (Set.range_nonempty x)
    (show b - jump < b by linarith)
  refine ⟨N, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rcases hu k with h|h
    · exact h.trans ih
    · have hh : x (k+1) ≤ b := le_csSup hb (Set.mem_range_self _)
      linarith [h.2]

/-- On an infinite execution the penalty stabilizes on every trial,
including rejected trials, after some finite stage. -/
theorem penalty_tail {jump cutoff : ℝ} (hr : p.PenaltyPolicy jump cutoff)
    (hl : ∀ i, 1 ≤ i → ¬ p.terminatedAt i) :
    ∃ N : ℕ, 0 < p.sigmaStart (N+1) ∧
      ∀ k, N+1 ≤ k → p.sigmaStart k = p.sigmaStart (N+1) ∧
        ∀ i, i ≤ p.acceptedInnerIndex k → p.sigma k i = p.sigmaStart k := by
  have hv (i : ℕ) (hi : 1 ≤ i) : p.Live i := ⟨hi,fun j hj _ => hl j hj⟩
  have he (k : ℕ) (hk : 1 ≤ k) : p.sigmaStart (k+1) = p.acceptedPenaltyParameter k :=
    p.sigmaStart_succ_eq_sigma hk (hl _ hk)
  obtain ⟨N,hN⟩ := threshold_stabilizes (x := fun k => p.sigmaStart (k+1))
    (cutoff := cutoff) hr.jump_pos (by
      intro k
      rw [he (k+1) (by omega)]
      rcases hr.update _ (hv (k+1) (by omega)) with hu|hu
      · exact Or.inl (hu _ le_rfl)
      · exact Or.inr hu)
  have hc (k : ℕ) (hk : N+1 ≤ k) : p.sigmaStart k = p.sigmaStart (N+1) := by
    cases k with
    | zero => omega
    | succ k => exact hN k (by omega)
  refine ⟨N, p.start_pos_before_stop hr (by omega) (fun i hi _ => hl i hi), ?_⟩
  intro k hk
  refine ⟨hc k hk, ?_⟩
  rcases hr.update k (hv k (by omega)) with hu|hu
  · exact hu
  · have hj := hr.jump_pos
    have heq := he k (by omega)
    linarith only [hu.2, hj, heq, hc k hk, hc (k+1) (by omega)]

end PowellYuanMethod

namespace SmoothExactPenaltyMethod

/-- The equality-constrained problem data are preserved by a restart. -/
def tail (p : SmoothExactPenaltyMethod n m) (N : ℕ) (hp : 0 < p.sigmaStart (N+1)) :
    SmoothExactPenaltyMethod n m where
  toPowellYuanMethod := p.toPowellYuanMethod.tail N hp
  constraintValue k := p.constraintValue (N+k)
  constraintJacobian := p.constraintJacobian
  sqpSubproblem_mem_iff k := p.sqpSubproblem_mem_iff (N+k)

end SmoothExactPenaltyMethod
