/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecificLimits.AffineRecurrence
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Error bounds for transported increments

A state pairs a base parameter with a real increment. The step preserves
an invariant set, scales the increment norm by at most a transport factor,
and bounds the current error by a multiple of the next error plus a term
proportional to the current increment norm. Iteration bounds the initial
error by a weighted terminal error and a finite geometric sum whose ratio
is the product of the contraction and transport factors. A uniform increment
radius and terminal error bound give a common budget on the invariant set.
-/

public section

open scoped BigOperators

universe u

namespace LocalCutoff.GraphTransform

/-- A transported-increment state consists of a base parameter and a scalar
increment carried from that parameter. -/
abbrev TransportedIncrementState (Θ : Type u) := Θ × ℝ

/-- Recurrence data for a transported two-point error,
including the contraction factor, increment transport factor, and forcing scale. -/
structure TransportedIncrementRecurrenceData
    (Θ : Type u) (K : Set (TransportedIncrementState Θ)) where
  step : TransportedIncrementState Θ → TransportedIncrementState Θ
  error : TransportedIncrementState Θ → ℝ
  contraction : ℝ
  transport : ℝ
  forcing : ℝ
  contraction_nonneg : 0 ≤ contraction
  transport_nonneg : 0 ≤ transport
  forcing_nonneg : 0 ≤ forcing
  step_mem : ∀ s, s ∈ K → step s ∈ K
  recurrence : ∀ s ∈ K,
    error s ≤ contraction * error (step s) + forcing * ‖s.2‖
  increment_norm_le : ∀ s ∈ K,
    ‖(step s).2‖ ≤ transport * ‖s.2‖

/-- The pointwise forcing is the forcing scale times the norm of the current increment. -/
@[expose] noncomputable def TransportedIncrementRecurrenceData.forcingTerm
    {Θ : Type u} {K : Set (TransportedIncrementState Θ)}
    (data : TransportedIncrementRecurrenceData Θ K) (s : TransportedIncrementState Θ) : ℝ :=
  data.forcing * ‖s.2‖

/-- At the `n`th iterate of a state in the invariant set, the increment norm is bounded
by its initial norm times the `n`th power of the transport factor. -/
theorem TransportedIncrementRecurrenceData.iterate_increment_norm_le
    {Θ : Type u} {K : Set (TransportedIncrementState Θ)}
    (data : TransportedIncrementRecurrenceData Θ K)
    {s : TransportedIncrementState Θ} (hs : s ∈ K) (n : ℕ) :
    ‖((data.step^[n]) s).2‖ ≤ data.transport ^ n * ‖s.2‖ := by
  have hstep : Set.MapsTo data.step K K := fun x hx ↦ data.step_mem x hx
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        ‖(data.step ((data.step^[n]) s)).2‖ ≤
            data.transport * ‖((data.step^[n]) s).2‖ :=
          data.increment_norm_le _ (hstep.iterate n hs)
        _ ≤ data.transport * (data.transport ^ n * ‖s.2‖) :=
          mul_le_mul_of_nonneg_left ih data.transport_nonneg
        _ = data.transport ^ (n + 1) * ‖s.2‖ := by
          rw [pow_succ]
          ring

/-- Iterating the scalar error recurrence on the invariant set gives a weighted
terminal error and a geometric forcing budget scaled by the original increment norm. -/
theorem TransportedIncrementRecurrenceData.iterate
    {Θ : Type u} {K : Set (TransportedIncrementState Θ)}
    (data : TransportedIncrementRecurrenceData Θ K)
    {s : TransportedIncrementState Θ} (hs : s ∈ K) (n : ℕ) :
    data.error s ≤
      data.contraction ^ n * data.error ((data.step^[n]) s) +
        data.forcing * ‖s.2‖ *
          ∑ j ∈ Finset.range n,
            (data.contraction * data.transport) ^ j := by
  have hstep : Set.MapsTo data.step K K := fun x hx ↦ data.step_mem x hx
  have hiterate := AffineRecurrence.le_iterate (g := data.forcingTerm)
    data.contraction_nonneg hstep data.recurrence n hs
  refine hiterate.trans (add_le_add_right ?_ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc
    data.contraction ^ j * data.forcingTerm ((data.step^[j]) s) ≤
        data.contraction ^ j * (data.forcing * (data.transport ^ j * ‖s.2‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (data.iterate_increment_norm_le hs j) data.forcing_nonneg)
        (pow_nonneg data.contraction_nonneg j)
    _ = (data.forcing * ‖s.2‖) * (data.contraction * data.transport) ^ j := by
      rw [mul_pow]
      ring

/-- A finite transported-increment certificate combines a uniform increment radius,
a terminal error bound after the prescribed number of steps, and a budget for
their weighted contribution to the initial error. -/
structure FiniteTransportedIncrementBudgetCertificate
    (Θ : Type u) (K : Set (TransportedIncrementState Θ)) where
  recurrenceData : TransportedIncrementRecurrenceData Θ K
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  steps : ℕ
  terminalBound : ℝ
  budget : ℝ
  increment_norm_le : ∀ s ∈ K, ‖s.2‖ ≤ radius
  terminal_error_le : ∀ s ∈ K,
    recurrenceData.error ((recurrenceData.step^[steps]) s) ≤ terminalBound
  weighted_budget_le :
    recurrenceData.contraction ^ steps * terminalBound +
        recurrenceData.forcing * radius *
          ∑ j ∈ Finset.range steps,
            (recurrenceData.contraction * recurrenceData.transport) ^ j ≤ budget

/-- The required budget is the weighted terminal error bound plus the geometric
forcing bound computed from the increment radius. -/
@[expose] noncomputable def FiniteTransportedIncrementBudgetCertificate.requiredBudget
    {Θ : Type u} {K : Set (TransportedIncrementState Θ)}
    (certificate : FiniteTransportedIncrementBudgetCertificate Θ K) : ℝ :=
  certificate.recurrenceData.contraction ^ certificate.steps * certificate.terminalBound +
    certificate.recurrenceData.forcing * certificate.radius *
      ∑ j ∈ Finset.range certificate.steps,
        (certificate.recurrenceData.contraction * certificate.recurrenceData.transport) ^ j

/-- A finite transported-increment certificate bounds the initial scalar error
at any state in the invariant set by its declared terminal-plus-forcing budget. -/
theorem FiniteTransportedIncrementBudgetCertificate.error_le_budget
    {Θ : Type u} {K : Set (TransportedIncrementState Θ)}
    (certificate : FiniteTransportedIncrementBudgetCertificate Θ K)
    {s : TransportedIncrementState Θ} (hs : s ∈ K) :
    certificate.recurrenceData.error s ≤ certificate.budget := by
  have hiter := certificate.recurrenceData.iterate hs certificate.steps
  have hterminal := certificate.terminal_error_le s hs
  have hincrement := certificate.increment_norm_le s hs
  calc
    certificate.recurrenceData.error s ≤
        certificate.recurrenceData.contraction ^ certificate.steps *
            certificate.recurrenceData.error
              ((certificate.recurrenceData.step^[certificate.steps]) s) +
          certificate.recurrenceData.forcing * ‖s.2‖ *
            ∑ j ∈ Finset.range certificate.steps,
              (certificate.recurrenceData.contraction *
                certificate.recurrenceData.transport) ^ j := hiter
    _ ≤ certificate.requiredBudget := by
      unfold FiniteTransportedIncrementBudgetCertificate.requiredBudget
      have hpow : 0 ≤ certificate.recurrenceData.contraction ^ certificate.steps :=
        pow_nonneg certificate.recurrenceData.contraction_nonneg _
      have hsum : 0 ≤ ∑ j ∈ Finset.range certificate.steps,
          (certificate.recurrenceData.contraction *
            certificate.recurrenceData.transport) ^ j := by
        apply Finset.sum_nonneg
        intro j hj
        exact pow_nonneg
          (mul_nonneg certificate.recurrenceData.contraction_nonneg
            certificate.recurrenceData.transport_nonneg) _
      have hterm :
          certificate.recurrenceData.contraction ^ certificate.steps *
              certificate.recurrenceData.error
                ((certificate.recurrenceData.step^[certificate.steps]) s) ≤
            certificate.recurrenceData.contraction ^ certificate.steps *
              certificate.terminalBound :=
        mul_le_mul_of_nonneg_left hterminal hpow
      have hforce :
          certificate.recurrenceData.forcing * ‖s.2‖ *
              ∑ j ∈ Finset.range certificate.steps,
                (certificate.recurrenceData.contraction *
                  certificate.recurrenceData.transport) ^ j ≤
            certificate.recurrenceData.forcing * certificate.radius *
              ∑ j ∈ Finset.range certificate.steps,
                (certificate.recurrenceData.contraction *
                  certificate.recurrenceData.transport) ^ j := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hincrement
            certificate.recurrenceData.forcing_nonneg) hsum
      exact add_le_add hterm hforce
    _ ≤ certificate.budget := certificate.weighted_budget_le

/-- At a pair in the invariant set, a finite transported-increment certificate
bounds the initial increment norm by its radius and the iterated error by its
terminal bound. Both the weighted terminal-plus-forcing estimate and the
initial error are bounded by the certificate's budget. -/
theorem FiniteTransportedIncrementBudgetCertificate.bounds_at_pair
    {Θ : Type u} {K : Set (TransportedIncrementState Θ)}
    (certificate : FiniteTransportedIncrementBudgetCertificate Θ K)
    {u : Θ} {t : ℝ} (hstate : (u, t) ∈ K) :
    ‖t‖ ≤ certificate.radius ∧
      certificate.recurrenceData.error
          ((certificate.recurrenceData.step^[certificate.steps]) (u, t)) ≤
        certificate.terminalBound ∧
      certificate.recurrenceData.contraction ^ certificate.steps *
            certificate.terminalBound +
          certificate.recurrenceData.forcing * certificate.radius *
            ∑ j ∈ Finset.range certificate.steps,
              (certificate.recurrenceData.contraction *
                certificate.recurrenceData.transport) ^ j ≤ certificate.budget ∧
      certificate.recurrenceData.error (u, t) ≤ certificate.budget := by
  exact ⟨certificate.increment_norm_le (u, t) hstate,
    certificate.terminal_error_le (u, t) hstate,
    certificate.weighted_budget_le,
    certificate.error_le_budget hstate⟩

/-- If the increment norms on the invariant set are bounded by a nonnegative
radius and the errors after the prescribed number of steps are uniformly bounded,
the weighted terminal bound plus the geometric forcing bound computed from that
radius gives a budget for the initial error at every pair in the set. -/
theorem TransportedIncrementRecurrenceData.error_le_budget_of_fields
    {Θ : Type u} {K : Set (TransportedIncrementState Θ)}
    (data : TransportedIncrementRecurrenceData Θ K)
    (radius : ℝ) (radius_nonneg : 0 ≤ radius) (steps : ℕ)
    (terminalBound budget : ℝ)
    (increment_norm_le : ∀ s ∈ K, ‖s.2‖ ≤ radius)
    (terminal_error_le : ∀ s ∈ K,
      data.error ((data.step^[steps]) s) ≤ terminalBound)
    (weighted_budget_le :
      data.contraction ^ steps * terminalBound +
          data.forcing * radius *
            ∑ j ∈ Finset.range steps,
              (data.contraction * data.transport) ^ j ≤ budget)
    {u : Θ} {t : ℝ} (hstate : (u, t) ∈ K) :
    data.error (u, t) ≤ budget := by
  let certificate : FiniteTransportedIncrementBudgetCertificate Θ K :=
    { recurrenceData := data
      radius := radius
      radius_nonneg := radius_nonneg
      steps := steps
      terminalBound := terminalBound
      budget := budget
      increment_norm_le := increment_norm_le
      terminal_error_le := terminal_error_le
      weighted_budget_le := weighted_budget_le }
  exact certificate.error_le_budget hstate

end LocalCutoff.GraphTransform
