/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecificLimits.TransportedIncrement

/-!
# Recurrence for predecessor secant defects

The recurrence transports a pair $(u,t)$ to the center obtained by applying
the forward and inverse coordinate maps in sequence and the increment
obtained by taking the inverse-coordinate difference at $u+t$ and $u$.
The error is the norm of the predecessor secant defect at the pair.

A finite transported-increment budget bounds this error by iterating the
contractive recurrence and summing the contributions of the transported
increments.
-/

public section

open scoped BigOperators

universe u

namespace LocalCutoff.GraphTransform

/-- The predecessor successor at `(u, t)` has center `inverse (forward u)`
and increment `inverse (u + t) - inverse u`. -/
@[expose] noncomputable def predecessorSecantStep
    (forward inverse : ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (inverse (forward s.1), inverse (s.1 + s.2) - inverse s.1)

/-- The scalar predecessor error at `(u, t)` is the norm of the defect at that pair. -/
@[expose] def predecessorSecantError
    {E : Type u} [NormedAddCommGroup E]
    (defect : ℝ → ℝ → E) (s : ℝ × ℝ) : ℝ :=
  ‖defect s.1 s.2‖

/-- The predecessor successor evaluated at an explicit center and increment pair. -/
theorem predecessorSecantStep_pair
    (forward inverse : ℝ → ℝ) (u t : ℝ) :
    predecessorSecantStep forward inverse (u, t) =
      (inverse (forward u), inverse (u + t) - inverse u) := by
  rfl

/-- A predecessor secant recurrence on `K` identifies the transported-increment
step with the inverse-center successor and the scalar error with the defect norm. -/
structure PredecessorSecantRecurrence
    (E : Type u) [NormedAddCommGroup E]
    (K : Set (ℝ × ℝ)) where
  defect : ℝ → ℝ → E
  forward : ℝ → ℝ
  inverse : ℝ → ℝ
  data : TransportedIncrementRecurrenceData ℝ K
  step_eq : data.step = predecessorSecantStep forward inverse
  error_eq : data.error = predecessorSecantError defect

/-- A finite transported-increment budget certificate gives a predecessor secant
recurrence when its step is the predecessor secant step for the given coordinate
maps and its error is the norm of the given defect. -/
@[expose] def PredecessorSecantRecurrence.ofBudgetCertificate
    {E : Type u} [NormedAddCommGroup E] {K : Set (ℝ × ℝ)}
    (certificate : FiniteTransportedIncrementBudgetCertificate ℝ K)
    (defect : ℝ → ℝ → E) (forward inverse : ℝ → ℝ)
    (step_eq : certificate.recurrenceData.step = predecessorSecantStep forward inverse)
    (error_eq : certificate.recurrenceData.error = predecessorSecantError defect) :
    PredecessorSecantRecurrence E K :=
  { defect := defect
    forward := forward
    inverse := inverse
    data := certificate.recurrenceData
    step_eq := step_eq
    error_eq := error_eq }

/-- At a pair in `K`, the predecessor error is bounded by the contraction
factor times the error at the explicit successor plus the forcing scale times
the current increment norm. -/
theorem PredecessorSecantRecurrence.recurrence_at_pair
    {E : Type u} [NormedAddCommGroup E]
    {K : Set (ℝ × ℝ)}
    (certificate : PredecessorSecantRecurrence E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    predecessorSecantError certificate.defect (u, t) ≤
      certificate.data.contraction * predecessorSecantError certificate.defect
        (certificate.inverse (certificate.forward u),
          certificate.inverse (u + t) - certificate.inverse u) +
      certificate.data.forcing * ‖t‖ := by
  have hrec := certificate.data.recurrence (u, t) hstate
  simpa only [certificate.error_eq, certificate.step_eq,
    predecessorSecantStep_pair] using hrec

/-- The inverse-center successor of a pair in `K` also lies in `K`. -/
theorem PredecessorSecantRecurrence.step_mem_at_pair
    {E : Type u} [NormedAddCommGroup E]
    {K : Set (ℝ × ℝ)}
    (certificate : PredecessorSecantRecurrence E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    (certificate.inverse (certificate.forward u),
      certificate.inverse (u + t) - certificate.inverse u) ∈ K := by
  simpa only [certificate.step_eq, predecessorSecantStep_pair] using
    certificate.data.step_mem (u, t) hstate

/-- At a pair in `K`, the norm of the increment through the inverse coordinate
is at most the transport factor times the original increment norm. -/
theorem PredecessorSecantRecurrence.increment_norm_le_at_pair
    {E : Type u} [NormedAddCommGroup E]
    {K : Set (ℝ × ℝ)}
    (certificate : PredecessorSecantRecurrence E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    ‖certificate.inverse (u + t) - certificate.inverse u‖ ≤
      certificate.data.transport * ‖t‖ := by
  simpa only [certificate.step_eq, predecessorSecantStep_pair] using
    certificate.data.increment_norm_le (u, t) hstate

/-- Every iterate of the stored recurrence step agrees with the corresponding
iterate of the predecessor successor. -/
theorem PredecessorSecantRecurrence.step_iterate_eq
    {E : Type u} [NormedAddCommGroup E]
    {K : Set (ℝ × ℝ)}
    (certificate : PredecessorSecantRecurrence E K)
    (n : ℕ) (s : ℝ × ℝ) :
    (certificate.data.step^[n]) s =
      ((predecessorSecantStep certificate.forward certificate.inverse)^[n]) s := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      simpa only [Function.iterate_succ_apply', certificate.step_eq, ih]

/-- If the increment norms on `K` have a uniform nonnegative radius bound and
the defect norm after `steps` successor steps is uniformly bounded there, the
contraction-weighted terminal bound plus the geometric forcing bound gives a
budget for the initial defect norm at every pair in `K`. -/
theorem PredecessorSecantRecurrence.error_le_budget
    {E : Type u} [NormedAddCommGroup E]
    {K : Set (ℝ × ℝ)}
    (certificate : PredecessorSecantRecurrence E K)
    (radius : ℝ) (radius_nonneg : 0 ≤ radius) (steps : ℕ)
    (terminalBound budget : ℝ)
    (increment_norm_le : ∀ s ∈ K, ‖s.2‖ ≤ radius)
    (terminal_error_le : ∀ s ∈ K,
      predecessorSecantError certificate.defect
        ((predecessorSecantStep certificate.forward certificate.inverse)^[steps] s) ≤
      terminalBound)
    (weighted_budget_le :
      certificate.data.contraction ^ steps * terminalBound +
          certificate.data.forcing * radius *
            ∑ j ∈ Finset.range steps,
              (certificate.data.contraction * certificate.data.transport) ^ j ≤ budget)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    predecessorSecantError certificate.defect (u, t) ≤ budget := by
  have hterminal : ∀ s ∈ K,
      certificate.data.error ((certificate.data.step^[steps]) s) ≤ terminalBound := by
    intro s hs
    simpa only [certificate.error_eq, certificate.step_iterate_eq] using
      terminal_error_le s hs
  simpa only [certificate.error_eq] using
    (certificate.data.error_le_budget_of_fields
      radius radius_nonneg steps terminalBound budget
      increment_norm_le hterminal weighted_budget_le hstate)

end LocalCutoff.GraphTransform
