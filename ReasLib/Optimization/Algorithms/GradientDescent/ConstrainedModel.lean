/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Papers/SmoothMinimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Normed.Dual
public import ReasLib.Order.Minimizer
import Mathlib.Tactic.Linarith

/-! # Constrained quadratic models for smooth optimization -/

@[expose] public section

namespace ReasLib.Optimization

/-- Selects a feasible minimizer of the linearized objective plus the squared displacement
penalty with coefficient `L / 2`. If several minimizers exist, the choice is arbitrary.
If the model has no minimizer on `Q`, the step returns `x`. -/
noncomputable def linearizedQuadraticStep {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f : E → ℝ) (L : ℝ) (x : Q) : Q := by
  classical
  let g : E → ℝ := fun y =>
    ((fderiv ℝ f x).toLinearMap) (y - x) + (L / 2) * ‖y - x‖ ^ 2
  by_cases h : ∃ y : Q, IsMinOn g Q (y : E)
  · exact Classical.choose h
  · exact x

/-- The objective is convex and differentiable within a closed convex feasible set.
The ambient Fréchet derivative satisfies the algebraic dual-norm Lipschitz bound on the set
with constant `L > 0`. -/
def IsSmoothConvexProblem {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : Set E) (f : E → ℝ) (L : ℝ) : Prop :=
  IsClosed Q ∧ Convex ℝ Q ∧ ConvexOn ℝ Q f ∧ DifferentiableOn ℝ f Q ∧ 0 < L ∧
    ∀ x ∈ Q, ∀ y ∈ Q,
      Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) ≤
        L * ‖x - y‖

/-- On a closed feasible set in a finite-dimensional real normed space, the model based
at a feasible point attains its minimum when the quadratic coefficient `L / 2` is positive. -/
lemma exists_isMinOn_linearizedQuadraticModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hQ_closed : IsClosed Q) {f : E → ℝ} {L : ℝ}
    (hL : 0 < L) (x : Q) :
    ∃ y : Q,
      IsMinOn
        (fun y : E =>
          ((fderiv ℝ f x).toLinearMap) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
        Q (y : E) := by
  classical
  let g : E → ℝ := fun y =>
    ((fderiv ℝ f x).toLinearMap) (y - x) + (L / 2) * ‖y - x‖ ^ 2
  let s : Module.Dual ℝ E := (fderiv ℝ f x).toLinearMap
  let M : ℝ := Module.Dual.unitSphereSup (-s)
  let R : ℝ := max 0 (2 * M / L)
  let K : Set E := Metric.closedBall (x : E) R ∩ Q
  have hR_nonneg : 0 ≤ R := by
    exact le_max_left _ _
  have hxK : (x : E) ∈ K := by
    refine ⟨?_, x.property⟩
    simpa using (Metric.mem_closedBall_self (x := (x : E)) hR_nonneg)
  have hK_nonempty : K.Nonempty := ⟨x, hxK⟩
  have hK_compact : IsCompact K := by
    have hball : IsCompact (Metric.closedBall (x : E) R) :=
      isCompact_closedBall (x := (x : E)) (r := R)
    simpa [K, Set.inter_comm] using (hball.inter_right hQ_closed)
  have hcont_g : Continuous g := by
    have hcont_s : Continuous fun y : E => s y := by
      simpa using (s.continuous_of_finiteDimensional)
    have hcont_lin : Continuous fun y : E => s (y - x) := by
      have hcont_sy : Continuous fun y : E => s y := hcont_s
      have hcont_sub : Continuous fun y : E => s y - s x := hcont_sy.sub continuous_const
      simpa [map_sub] using hcont_sub
    have hnorm : Continuous fun y : E => ‖y - x‖ := by
      simpa using (continuous_id.sub continuous_const).norm
    have hpow : Continuous fun y : E => ‖y - x‖ ^ 2 := by
      simpa using! hnorm.pow 2
    have hquad : Continuous fun y : E => (L / 2) * ‖y - x‖ ^ 2 :=
      continuous_const.mul hpow
    simpa [g] using! hcont_lin.add hquad
  have hcont_g_on : ContinuousOn g K := hcont_g.continuousOn
  obtain ⟨y, hyK, hyminK⟩ := hK_compact.exists_isMinOn hK_nonempty hcont_g_on
  have hyQ : y ∈ Q := hyK.2
  have hxg : g x = 0 := by
    simp [g]
  have hy0 : g y ≤ 0 := by
    have hxy : g y ≤ g x := (isMinOn_iff.mp hyminK) x hxK
    simpa [hxg] using hxy
  have houtside :
      ∀ z ∈ Q, R ≤ ‖z - x‖ → 0 ≤ g z := by
    intro z hzQ hzR
    have hR' : 2 * M / L ≤ ‖z - x‖ := by
      exact le_trans (le_max_right _ _) hzR
    have hR'' : 2 * M ≤ ‖z - x‖ * L := by
      have h := (div_le_iff₀ hL).1 hR'
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hlin : s (z - x) ≥ -M * ‖z - x‖ := by
      have h :=
        Module.Dual.apply_le_unitSphereSup_mul_norm (-s) (z - x)
      have h' : -s (z - x) ≤ M * ‖z - x‖ := by
        simpa [M, s] using! h
      linarith
    have hlin' : -M * ‖z - x‖ ≤ s (z - x) := by
      linarith [hlin]
    have hbound : -M * ‖z - x‖ + (L / 2) * ‖z - x‖ ^ 2 ≤ g z := by
      have hsum := add_le_add_right hlin' ((L / 2) * ‖z - x‖ ^ 2)
      simpa [g, s, add_comm, add_left_comm, add_assoc] using hsum
    have hquad : 0 ≤ -M * ‖z - x‖ + (L / 2) * ‖z - x‖ ^ 2 := by
      have hr : 0 ≤ ‖z - x‖ := norm_nonneg _
      nlinarith [hR'', hr, hL]
    exact le_trans hquad hbound
  have hyminQ : IsMinOn g Q y := by
    intro z hzQ
    by_cases hzR : ‖z - x‖ ≤ R
    · have hzball : z ∈ Metric.closedBall (x : E) R := by
        have : dist z x ≤ R := by
          simpa [dist_eq_norm] using hzR
        exact (Metric.mem_closedBall).2 this
      have hzK : z ∈ K := ⟨hzball, hzQ⟩
      exact (isMinOn_iff.mp hyminK) z hzK
    · have hzR' : R ≤ ‖z - x‖ := le_of_not_ge hzR
      have hgz : 0 ≤ g z := houtside z hzQ hzR'
      exact le_trans hy0 hgz
  refine ⟨⟨y, hyQ⟩, ?_⟩
  simpa [g] using hyminQ

/-- If the quadratic model attains its minimum on the feasible set, the selected step minimizes it. -/
lemma linearizedQuadraticStep_isMinOn_of_exists {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f : E → ℝ} {L : ℝ} (x : Q)
    (h :
      ∃ y : Q,
        IsMinOn
          (fun y : E =>
            ((fderiv ℝ f x).toLinearMap) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
          Q (y : E)) :
    IsMinOn
      (fun y : E =>
        ((fderiv ℝ f x).toLinearMap) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
      Q (linearizedQuadraticStep Q f L x : E) := by
  classical
  simpa only [linearizedQuadraticStep, dif_pos h] using (Classical.choose_spec h)

/-- The constrained quadratic step minimizes the model on a closed feasible set when `L > 0`. -/
lemma linearizedQuadraticStep_isMinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hQ_closed : IsClosed Q) {f : E → ℝ} {L : ℝ}
    (hL : 0 < L) (x0 : Q) :
    IsMinOn
      (fun z : E =>
        ((fderiv ℝ f x0).toLinearMap) (z - x0) + (L / 2) * ‖z - x0‖ ^ 2)
      Q (linearizedQuadraticStep Q f L x0 : E) := by
  exact linearizedQuadraticStep_isMinOn_of_exists x0 (exists_isMinOn_linearizedQuadraticModel hQ_closed hL x0)

/-- On a closed feasible set with `L > 0`, the quadratic model's infimum equals
its value at the selected feasible step. -/
lemma sInf_linearizedQuadraticModel_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hQ_closed : IsClosed Q) {f : E → ℝ} {L : ℝ}
    (hL : 0 < L) (x : Q) :
    sInf
        ((fun y : E =>
          ((fderiv ℝ f x).toLinearMap) (y - x) +
            (L / 2) * ‖y - x‖ ^ 2) '' Q) =
      (fun y : E =>
        ((fderiv ℝ f x).toLinearMap) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
        (linearizedQuadraticStep Q f L x : E) := by
  exact (IsMinOn.isLeast_image (linearizedQuadraticStep Q f L x).property
    (linearizedQuadraticStep_isMinOn hQ_closed hL x)).csInf_eq

/-- On a closed convex feasible set, ambient differentiability and a positive dual-norm
Lipschitz constant `L` bound the new objective value by its old value plus the minimum of the
quadratic model. -/
theorem linearizedQuadraticStep_descent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace Real E] [FiniteDimensional Real E] {Q : Set E} (hQ_closed : IsClosed Q)
    (hQ_convex : Convex Real Q) {f : E → Real}
    (hf_diff : ∀ x ∈ Q, DifferentiableAt Real f x) {L : Real} (hL : 0 < L)
    (hgrad_lipschitz :
      forall x, x ∈ Q -> forall y, y ∈ Q ->
        Module.Dual.unitSphereSup ((fderiv Real f x).toLinearMap - (fderiv Real f y).toLinearMap) <=
          L * norm (x - y)) :
    forall x : Q,
      f (linearizedQuadraticStep Q f L x) <= f x + sInf
        ((fun y =>
          ((fderiv Real f x).toLinearMap) (y - x) +
            (L / 2) * norm (y - x) ^ 2) '' Q) := by
  intro x
  have hx : (x : E) ∈ Q := x.property
  have hy : (linearizedQuadraticStep Q f L x : E) ∈ Q := (linearizedQuadraticStep Q f L x).property
  have hupper :=
    fderiv_upper_bound_of_dual_lipschitz (hQ_convex := hQ_convex) (f := f) (hf_diff := hf_diff)
      (hL := hL) (hgrad_lipschitz := hgrad_lipschitz) x hx (linearizedQuadraticStep Q f L x) hy
  let g : E → ℝ := fun y =>
    ((fderiv ℝ f x).toLinearMap) (y - x) + (L / 2) * ‖y - x‖ ^ 2
  have hval :
      sInf (g '' Q) = g (linearizedQuadraticStep Q f L x : E) := by
    simpa [g] using
      sInf_linearizedQuadraticModel_eq (hQ_closed := hQ_closed) (hL := hL) x
  have hupper' : f (linearizedQuadraticStep Q f L x) ≤ f x + g (linearizedQuadraticStep Q f L x : E) := by
    simpa [g, add_assoc] using hupper
  rwa [hval]

/-- On a convex feasible set with the dual-norm Lipschitz bound on the ambient derivative,
the quadratic model at the selected step bounds the change in the objective from above. -/
lemma sub_le_linearizedQuadraticStep_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} (hQ_convex : Convex ℝ Q) {f : E → ℝ}
    (hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x) {L : ℝ} (hL : 0 < L)
    (hgrad_lipschitz :
      ∀ x ∈ Q, ∀ y ∈ Q,
        Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) ≤
          L * ‖x - y‖)
    (x0 : Q) :
    ((fderiv ℝ f x0).toLinearMap) ((linearizedQuadraticStep Q f L x0 : E) - x0) +
        (L / 2) * ‖(linearizedQuadraticStep Q f L x0 : E) - x0‖ ^ 2 ≥
      f (linearizedQuadraticStep Q f L x0) - f x0 := by
  have hx0 : (x0 : E) ∈ Q := x0.property
  have hy0 : (linearizedQuadraticStep Q f L x0 : E) ∈ Q := (linearizedQuadraticStep Q f L x0).property
  have hupper :=
    fderiv_upper_bound_of_dual_lipschitz (hQ_convex := hQ_convex) (f := f) (hf_diff := hf_diff)
      (hL := hL) (hgrad_lipschitz := hgrad_lipschitz) x0 hx0 (linearizedQuadraticStep Q f L x0) hy0
  linarith only [hupper]

/-- At the next index, the selected iterate minimizes the objective among the previous
selected iterate, the new trial point, and the constrained quadratic step from it. -/
def IsMonotoneQuadraticSelection {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f : E → ℝ) (L : ℝ)
    (xSeq ySeq : ℕ → Q) (k : ℕ) : Prop :=
  let ytilde : Q := linearizedQuadraticStep Q f L (xSeq (Nat.succ k))
  let S : Set Q := ({ySeq k} ∪ {xSeq (Nat.succ k)} ∪ {ytilde})
  ySeq (Nat.succ k) ∈ S ∧ ∀ z ∈ S, f (ySeq (Nat.succ k)) ≤ f z

/-- The quadratic selection condition is membership in the three candidates together
with an objective value at most that of every candidate. -/
theorem isMonotoneQuadraticSelection_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f : E → ℝ) (L : ℝ)
    (xSeq ySeq : ℕ → Q) (k : ℕ) :
    IsMonotoneQuadraticSelection Q f L xSeq ySeq k ↔
      let ytilde : Q := linearizedQuadraticStep Q f L (xSeq (Nat.succ k))
      let S : Set Q := ({ySeq k} ∪ {xSeq (Nat.succ k)} ∪ {ytilde})
      ySeq (Nat.succ k) ∈ S ∧ ∀ z ∈ S, f (ySeq (Nat.succ k)) ≤ f z :=
  Iff.rfl

/-- Successive three-candidate quadratic selections give nonincreasing objective values.
If the initial selected value is at most the initial trial value, every selected
value is at most the initial trial value. -/
theorem monotoneQuadraticSelection_bounds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} {f : E → ℝ} {L : ℝ}
    (xSeq ySeq : ℕ → Q) (hselect : ∀ k, IsMonotoneQuadraticSelection Q f L xSeq ySeq k)
    (h0 : f (ySeq 0) ≤ f (xSeq 0)) :
    (∀ k, f (ySeq (k + 1)) ≤ f (ySeq k)) ∧ (∀ k, f (ySeq k) ≤ f (xSeq 0)) := by
  have hmono_succ : ∀ k, f (ySeq (Nat.succ k)) ≤ f (ySeq k) := by
    intro k
    have hsel := (isMonotoneQuadraticSelection_iff Q f L xSeq ySeq k).mp (hselect k)
    rcases hsel with ⟨_, hy_min⟩
    have hyk_mem :
        ySeq k ∈
          (({ySeq k} : Set Q) ∪ {xSeq (Nat.succ k)} ∪
            {linearizedQuadraticStep Q f L (xSeq (Nat.succ k))}) := by
      simp
    exact hy_min (ySeq k) hyk_mem
  have hmono : ∀ k, f (ySeq (k + 1)) ≤ f (ySeq k) := by
    intro k
    exact hmono_succ k
  have hbound_to_y0 : ∀ k, f (ySeq k) ≤ f (ySeq 0) := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k hk =>
        exact le_trans (hmono_succ k) hk
  have hbound : ∀ k, f (ySeq k) ≤ f (xSeq 0) := by
    intro k
    exact le_trans (hbound_to_y0 k) h0
  exact ⟨hmono, hbound⟩

end ReasLib.Optimization
