/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.PredecessorSecantRecurrence
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.ResidualComposition
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring

/-!
# Endpoint recurrences for graph-jet secants

The endpoint recurrence certificate records how a secant defect splits into
a distinguished composition term transported by the inverse center map and
a finite sum of other terms. Bounds on that sum give an error estimate in
terms of the transported defect and a forcing term proportional to the
increment.

A left inverse transfers the uniform endpoint estimate to forward centers.
Under strict contraction and a uniform sublinear bound on the successor
defect, the forward defect is little-o of the increment if it vanishes at
zero. When this defect represents a first-order remainder, the estimate
gives the corresponding Fréchet derivative.
-/

public section

open scoped BigOperators Topology

universe u v

namespace LocalCutoff.GraphTransform

/-- A graph-jet endpoint recurrence certificate records the all-ones transport identity,
the filtered finite-branch decomposition, a finite transported-increment budget,
and a uniform endpoint recurrence with arbitrarily small forcing on pairs `(u, t)`. -/
structure GraphJetEndpointRecurrenceCertificate
    (ι : Type u) (E : Type v)
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set (ℝ × ℝ)) where
  budgetCertificate : FiniteTransportedIncrementBudgetCertificate ℝ K
  defect : ℝ → ℝ → E
  forward : ℝ → ℝ
  inverse : ℝ → ℝ
  stepEq : budgetCertificate.recurrenceData.step =
    predecessorSecantStep forward inverse
  errorEq : budgetCertificate.recurrenceData.error =
    fun s : ℝ × ℝ ↦ ‖defect s.1 s.2‖
  predecessorErrorEq : budgetCertificate.recurrenceData.error =
    predecessorSecantError defect
  distinguished : ι
  live : ℝ × ℝ → E
  allOnes : AllOnesBranchTransportCertificate ℝ E
  filtered : ℝ × ℝ → E
  branches : ι → ℝ × ℝ → E
  liveEqDefect : ∀ s, live s = defect s.1 s.2
  liveEqAllOnesAddFiltered : ∀ s,
    live s = allOnes.principal s.1 s.2 + filtered s
  filteredEqNonDistinguished : ∀ s,
    filtered s = ∑ i, if i = distinguished then 0 else branches i s
  transportedEqSuccessor : ∀ s,
    allOnes.transported s.1 s.2 =
      budgetCertificate.recurrenceData.contraction •
        defect (budgetCertificate.recurrenceData.step s).1
          (budgetCertificate.recurrenceData.step s).2
  branchScale : ℝ
  branchNormLe : ∀ i, i ≠ distinguished → ∀ s ∈ K,
    ‖branches i s‖ ≤ branchScale * ‖s.2‖
  branchBudgetLe :
    ((Fintype.card ι : ℝ) - 1) * branchScale ≤
      budgetCertificate.recurrenceData.forcing
  sourceEndpointRecurrence : ∀ η : ℝ, 0 < η →
    ∃ δ > 0, ∀ u s : ℝ, s ≠ 0 → ‖s‖ < δ →
      ‖defect u s‖ ≤
        budgetCertificate.recurrenceData.contraction *
            ‖defect (inverse u) (inverse (u + s) - inverse u)‖ +
          η * ‖s‖

/-- The endpoint certificate gives a predecessor secant recurrence with the same
center–increment pairs, coordinate maps, and defect. -/
@[expose] def GraphJetEndpointRecurrenceCertificate.toPredecessorRecurrence
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K) :
    PredecessorSecantRecurrence E K :=
  PredecessorSecantRecurrence.ofBudgetCertificate certificate.budgetCertificate
    certificate.defect certificate.forward certificate.inverse certificate.stepEq
    certificate.predecessorErrorEq

/-- The stored recurrence step at `(u, t)` is `(inverse (forward u), inverse (u + t) - inverse u)`. -/
theorem GraphJetEndpointRecurrenceCertificate.step_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    (u t : ℝ) :
    certificate.budgetCertificate.recurrenceData.step (u, t) =
      (certificate.inverse (certificate.forward u),
        certificate.inverse (u + t) - certificate.inverse u) := by
  have hstep := congrFun certificate.stepEq (u, t)
  simpa only [predecessorSecantStep_pair] using hstep

/-- The stored scalar error at `(u, t)` is the norm of the defect there. -/
theorem GraphJetEndpointRecurrenceCertificate.error_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    (u t : ℝ) :
    certificate.budgetCertificate.recurrenceData.error (u, t) =
      ‖certificate.defect u t‖ := by
  exact congrFun certificate.errorEq (u, t)

/-- The transported all-ones branch at a pair is the defect at the exact
inverse-coordinate successor scaled by the contraction factor. -/
theorem GraphJetEndpointRecurrenceCertificate.allOnes_transport_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    (u t : ℝ) :
    certificate.allOnes.transported u t =
      certificate.budgetCertificate.recurrenceData.contraction •
        certificate.defect (certificate.inverse (certificate.forward u))
          (certificate.inverse (u + t) - certificate.inverse u) := by
  have htransport := certificate.transportedEqSuccessor (u, t)
  rw [certificate.step_at_pair] at htransport
  exact htransport

/-- The principal all-ones branch at a pair equals the contraction-scaled defect
at the inverse-coordinate successor by the principal transport identity. -/
theorem GraphJetEndpointRecurrenceCertificate.allOnes_principal_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    (u t : ℝ) :
    certificate.allOnes.principal u t =
      certificate.budgetCertificate.recurrenceData.contraction •
        certificate.defect (certificate.inverse (certificate.forward u))
          (certificate.inverse (u + t) - certificate.inverse u) := by
  rw [certificate.allOnes.principal_eq_transported]
  exact certificate.allOnes_transport_at_pair u t

/-- At a pair in `K`, the norm of the sum of the non-distinguished branches is at most
the forcing coefficient times the increment norm. -/
theorem GraphJetEndpointRecurrenceCertificate.filtered_norm_le_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    ‖certificate.filtered (u, t)‖ ≤
      certificate.budgetCertificate.recurrenceData.forcing * ‖t‖ := by
  rw [certificate.filteredEqNonDistinguished]
  have hbudget := mul_le_mul_of_nonneg_right certificate.branchBudgetLe
    (norm_nonneg t)
  have hbudget' :
      ((Fintype.card ι : ℝ) - 1) *
          (certificate.branchScale * ‖t‖) ≤
        certificate.budgetCertificate.recurrenceData.forcing * ‖t‖ := by
    calc
      ((Fintype.card ι : ℝ) - 1) *
          (certificate.branchScale * ‖t‖) =
          (((Fintype.card ι : ℝ) - 1) * certificate.branchScale) * ‖t‖ := by
            ring
      _ ≤ certificate.budgetCertificate.recurrenceData.forcing * ‖t‖ := hbudget
  exact norm_sum_if_eq_zero_le
    (fun i ↦ certificate.branches i (u, t)) certificate.distinguished
    (certificate.branchScale * ‖t‖)
    (certificate.budgetCertificate.recurrenceData.forcing * ‖t‖)
    (fun i hi ↦ certificate.branchNormLe i hi (u, t) hstate) hbudget'

/-- At a pair in `K`, the principal and filtered branch estimates bound the defect norm
by the contraction-scaled successor defect norm plus the forcing term. -/
theorem GraphJetEndpointRecurrenceCertificate.branch_recurrence_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    ‖certificate.defect u t‖ ≤
      certificate.budgetCertificate.recurrenceData.contraction *
          ‖certificate.defect
            (certificate.budgetCertificate.recurrenceData.step (u, t)).1
            (certificate.budgetCertificate.recurrenceData.step (u, t)).2‖ +
        certificate.budgetCertificate.recurrenceData.forcing * ‖t‖ := by
  have hfiltered := certificate.filtered_norm_le_at_pair hstate
  have hprincipal :
      ‖certificate.allOnes.principal u t‖ ≤
        certificate.budgetCertificate.recurrenceData.contraction *
          ‖certificate.defect
            (certificate.budgetCertificate.recurrenceData.step (u, t)).1
            (certificate.budgetCertificate.recurrenceData.step (u, t)).2‖ := by
    calc
      ‖certificate.allOnes.principal u t‖ =
          ‖certificate.allOnes.transported u t‖ := by
        rw [certificate.allOnes.principal_eq_transported u t]
      _ = ‖certificate.budgetCertificate.recurrenceData.contraction •
            certificate.defect (certificate.inverse (certificate.forward u))
              (certificate.inverse (u + t) - certificate.inverse u)‖ := by
        rw [certificate.allOnes_transport_at_pair]
      _ = certificate.budgetCertificate.recurrenceData.contraction *
            ‖certificate.defect (certificate.inverse (certificate.forward u))
              (certificate.inverse (u + t) - certificate.inverse u)‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg certificate.budgetCertificate.recurrenceData.contraction_nonneg]
      _ ≤ certificate.budgetCertificate.recurrenceData.contraction *
            ‖certificate.defect
              (certificate.budgetCertificate.recurrenceData.step (u, t)).1
              (certificate.budgetCertificate.recurrenceData.step (u, t)).2‖ := by
        rw [certificate.step_at_pair]
  calc
    ‖certificate.defect u t‖ = ‖certificate.live (u, t)‖ := by
      rw [certificate.liveEqDefect]
    _ = ‖certificate.allOnes.principal u t + certificate.filtered (u, t)‖ := by
      rw [certificate.liveEqAllOnesAddFiltered]
    _ ≤ ‖certificate.allOnes.principal u t‖ +
          ‖certificate.filtered (u, t)‖ := norm_add_le _ _
    _ ≤ certificate.budgetCertificate.recurrenceData.contraction *
          ‖certificate.defect
            (certificate.budgetCertificate.recurrenceData.step (u, t)).1
            (certificate.budgetCertificate.recurrenceData.step (u, t)).2‖ +
          certificate.budgetCertificate.recurrenceData.forcing * ‖t‖ :=
      add_le_add hprincipal hfiltered

/-- At a pair in `K`, the predecessor recurrence bounds the defect norm by the
contraction-scaled defect norm at the explicit inverse-center successor plus forcing. -/
theorem GraphJetEndpointRecurrenceCertificate.recurrence_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    ‖certificate.defect u t‖ ≤
      certificate.budgetCertificate.recurrenceData.contraction *
          ‖certificate.defect
            (certificate.inverse (certificate.forward u))
            (certificate.inverse (u + t) - certificate.inverse u)‖ +
        certificate.budgetCertificate.recurrenceData.forcing * ‖t‖ := by
  exact PredecessorSecantRecurrence.recurrence_at_pair
    certificate.toPredecessorRecurrence hstate

/-- The branch decomposition gives the recurrence on `K` in terms of the stored scalar
error, successor step, and forcing coefficient. -/
theorem GraphJetEndpointRecurrenceCertificate.branch_recurrence_data
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K) :
    ∀ s ∈ K,
      certificate.budgetCertificate.recurrenceData.error s ≤
        certificate.budgetCertificate.recurrenceData.contraction *
            certificate.budgetCertificate.recurrenceData.error
              (certificate.budgetCertificate.recurrenceData.step s) +
          certificate.budgetCertificate.recurrenceData.forcing * ‖s.2‖ := by
  intro s hs
  rcases s with ⟨u, t⟩
  have hbranch := certificate.branch_recurrence_at_pair hs
  rw [certificate.errorEq, certificate.step_at_pair]
  rw [certificate.step_at_pair] at hbranch
  simpa only [Prod.fst, Prod.snd] using hbranch

/-- A predecessor recurrence uniform in the center transfers to forward coordinates
with the same radius and forcing coefficient when the inverse map is a left inverse. -/
theorem forwardEndpointRecurrenceOfTransport
    {E : Type u} [NormedAddCommGroup E]
    (defect : ℝ → ℝ → E) (forward inverse : ℝ → ℝ)
    (p η : ℝ)
    (hrec : ∃ δ > 0, ∀ u s : ℝ, s ≠ 0 → ‖s‖ < δ →
      ‖defect u s‖ ≤
        p * ‖defect (inverse u) (inverse (u + s) - inverse u)‖ +
          η * ‖s‖)
    (hleft : ∀ v, inverse (forward v) = v) :
    ∃ δ > 0, ∀ v s : ℝ, s ≠ 0 → ‖s‖ < δ →
      ‖defect (forward v) s‖ ≤
        p * ‖defect v (inverse (forward v + s) - v)‖ +
          η * ‖s‖ := by
  obtain ⟨δ, hδ, hrec⟩ := hrec
  refine ⟨δ, hδ, ?_⟩
  intro v s hs hsδ
  have hforward := hrec (forward v) s hs hsδ
  rw [hleft v] at hforward
  exact hforward

/-- The uniform endpoint recurrence with any positive forcing coefficient transfers
to forward centers when the inverse map is a left inverse. -/
theorem GraphJetEndpointRecurrenceCertificate.forwardEndpointRecurrence
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    (hleft : ∀ v, certificate.inverse (certificate.forward v) = v)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ v s : ℝ, s ≠ 0 → ‖s‖ < δ →
      ‖certificate.defect (certificate.forward v) s‖ ≤
        certificate.budgetCertificate.recurrenceData.contraction *
            ‖certificate.defect v
              (certificate.inverse (certificate.forward v + s) - v)‖ +
          η * ‖s‖ := by
  exact forwardEndpointRecurrenceOfTransport
    certificate.defect certificate.forward certificate.inverse
    certificate.budgetCertificate.recurrenceData.contraction η
    (certificate.sourceEndpointRecurrence η hη) hleft

/-- If the contraction factor is strictly less than one, the defect vanishes at zero,
and the successor defect is uniformly sublinear in the original increment, then
the defect is little-o of the increment at each forward center with a left inverse. -/
theorem GraphJetEndpointRecurrenceCertificate.isLittleOForwardOfSublinearSuccessor
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    (hleft : ∀ v, certificate.inverse (certificate.forward v) = v)
    (hcontraction : certificate.budgetCertificate.recurrenceData.contraction < 1)
    (hdefect_zero : ∀ v, certificate.defect v 0 = 0)
    (hsuccessor : ∀ ε : ℝ, 0 < ε →
      ∃ δ > 0, ∀ v s : ℝ, s ≠ 0 → ‖s‖ < δ →
        ‖certificate.defect v
          (certificate.inverse (certificate.forward v + s) - v)‖ ≤
          ε * ‖s‖) :
    ∀ v : ℝ,
      (fun h : ℝ ↦ certificate.defect (certificate.forward v) h) =o[𝓝 0]
        (fun h : ℝ ↦ h) := by
  intro v
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨δrec, hδrec, hrec⟩ :=
    certificate.forwardEndpointRecurrence hleft (ε / 2) hhalf
  obtain ⟨δsucc, hδsucc, hsucc⟩ := hsuccessor (ε / 2) hhalf
  let δ := min δrec δsucc
  have hδ : 0 < δ := lt_min hδrec hδsucc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hhδ : ‖h‖ < δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  by_cases hzero : h = 0
  · subst h
    rw [hdefect_zero]
    simp
  · have hhrec : ‖h‖ < δrec :=
      lt_of_lt_of_le hhδ (min_le_left _ _)
    have hhsucc : ‖h‖ < δsucc :=
      lt_of_lt_of_le hhδ (min_le_right _ _)
    have hrec' := hrec v h hzero hhrec
    have hsucc' := hsucc v h hzero hhsucc
    have hsucc_mul := mul_le_mul_of_nonneg_left hsucc'
      certificate.budgetCertificate.recurrenceData.contraction_nonneg
    have hsum := add_le_add_left hsucc_mul ((ε / 2) * ‖h‖)
    have hp_le : certificate.budgetCertificate.recurrenceData.contraction ≤ 1 :=
      le_of_lt hcontraction
    have hhalf_nonneg : 0 ≤ ε / 2 := hhalf.le
    have hfactor_nonneg : 0 ≤ (ε / 2) * ‖h‖ :=
      mul_nonneg hhalf_nonneg (norm_nonneg h)
    have hpterm :
        certificate.budgetCertificate.recurrenceData.contraction *
            ((ε / 2) * ‖h‖) ≤
          1 * ((ε / 2) * ‖h‖) :=
      mul_le_mul_of_nonneg_right hp_le hfactor_nonneg
    calc
      ‖certificate.defect (certificate.forward v) h‖ ≤
          certificate.budgetCertificate.recurrenceData.contraction *
              ‖certificate.defect v
                (certificate.inverse (certificate.forward v + h) - v)‖ +
            (ε / 2) * ‖h‖ := hrec'
      _ ≤ certificate.budgetCertificate.recurrenceData.contraction *
            ((ε / 2) * ‖h‖) + (ε / 2) * ‖h‖ := hsum
      _ ≤ 1 * ((ε / 2) * ‖h‖) + (ε / 2) * ‖h‖ :=
        add_le_add_left hpterm _
      _ = ε * ‖h‖ := by ring

/-- If the inverse map is a left inverse, the contraction is strict, the defect vanishes
at zero, and the successor defect is uniformly sublinear, then a function whose
translated first-order remainder is the forward defect has the stated Fréchet
derivative at every center. -/
theorem GraphJetEndpointRecurrenceCertificate.hasFDerivAt_of_sublinearSuccessor
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    (hleft : ∀ v, certificate.inverse (certificate.forward v) = v)
    (hcontraction : certificate.budgetCertificate.recurrenceData.contraction < 1)
    (hdefect_zero : ∀ v, certificate.defect v 0 = 0)
    (hsuccessor : ∀ ε : ℝ, 0 < ε →
      ∃ δ > 0, ∀ v s : ℝ, s ≠ 0 → ‖s‖ < δ →
        ‖certificate.defect v
          (certificate.inverse (certificate.forward v + s) - v)‖ ≤
          ε * ‖s‖)
    (p : ℝ → E) (A : ℝ →L[ℝ] E)
    (hrepresentation : ∀ v h : ℝ,
      certificate.defect (certificate.forward v) h =
        p (v + h) - p v - A h) :
    ∀ v, HasFDerivAt p A v := by
  intro v
  have hlittle := certificate.isLittleOForwardOfSublinearSuccessor hleft
    hcontraction hdefect_zero hsuccessor v
  have hrem :
      (fun h : ℝ ↦ p (v + h) - p v - A h) =o[𝓝 0] (fun h : ℝ ↦ h) := by
    exact hlittle.congr_left (fun h ↦ hrepresentation v h)
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr hrem

/-- The explicit inverse-center successor of a pair in `K` also lies in `K`. -/
theorem GraphJetEndpointRecurrenceCertificate.step_mem_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    (certificate.inverse (certificate.forward u),
      certificate.inverse (u + t) - certificate.inverse u) ∈ K := by
  exact PredecessorSecantRecurrence.step_mem_at_pair
    certificate.toPredecessorRecurrence hstate

/-- At a pair in `K`, the transported increment norm is at most the transport factor
times the original increment norm. -/
theorem GraphJetEndpointRecurrenceCertificate.increment_norm_le_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    ‖certificate.inverse (u + t) - certificate.inverse u‖ ≤
      certificate.budgetCertificate.recurrenceData.transport * ‖t‖ := by
  exact PredecessorSecantRecurrence.increment_norm_le_at_pair
    certificate.toPredecessorRecurrence hstate

/-- At a pair in `K`, the finite budget bounds the increment and terminal defect norms,
the weighted terminal and forcing contribution, and the initial defect norm. -/
theorem GraphJetEndpointRecurrenceCertificate.bounds_at_pair
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    ‖t‖ ≤ certificate.budgetCertificate.radius ∧
      ‖certificate.defect
          ((certificate.budgetCertificate.recurrenceData.step^[
            certificate.budgetCertificate.steps]) (u, t)).1
          ((certificate.budgetCertificate.recurrenceData.step^[
            certificate.budgetCertificate.steps]) (u, t)).2‖ ≤
        certificate.budgetCertificate.terminalBound ∧
      certificate.budgetCertificate.recurrenceData.contraction ^
            certificate.budgetCertificate.steps *
          certificate.budgetCertificate.terminalBound +
        certificate.budgetCertificate.recurrenceData.forcing *
            certificate.budgetCertificate.radius *
          ∑ j ∈ Finset.range certificate.budgetCertificate.steps,
            (certificate.budgetCertificate.recurrenceData.contraction *
              certificate.budgetCertificate.recurrenceData.transport) ^ j ≤
        certificate.budgetCertificate.budget ∧
      ‖certificate.defect u t‖ ≤ certificate.budgetCertificate.budget := by
  obtain ⟨hincrement, hterminal, hweighted, herror⟩ :=
    FiniteTransportedIncrementBudgetCertificate.bounds_at_pair
      certificate.budgetCertificate hstate
  have hterminal' :
      ‖certificate.defect
          ((certificate.budgetCertificate.recurrenceData.step^[
            certificate.budgetCertificate.steps]) (u, t)).1
          ((certificate.budgetCertificate.recurrenceData.step^[
            certificate.budgetCertificate.steps]) (u, t)).2‖ ≤
        certificate.budgetCertificate.terminalBound := by
    rw [certificate.errorEq] at hterminal
    exact hterminal
  have herror' : ‖certificate.defect u t‖ ≤ certificate.budgetCertificate.budget := by
    rw [certificate.errorEq] at herror
    exact herror
  exact ⟨hincrement, hterminal', hweighted, herror'⟩

/-- The finite transported-increment budget used by the endpoint recurrence is its
stored budget certificate. -/
@[expose] def GraphJetEndpointRecurrenceCertificate.to_finite_budget
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K) :
    FiniteTransportedIncrementBudgetCertificate ℝ K :=
  certificate.budgetCertificate

/-- At a pair in `K`, the norm of the live branch is at most the stored finite budget. -/
theorem GraphJetEndpointRecurrenceCertificate.live_norm_le_budget
    {ι : Type u} {E : Type v}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × ℝ)}
    (certificate : GraphJetEndpointRecurrenceCertificate ι E K)
    {u t : ℝ} (hstate : (u, t) ∈ K) :
    ‖certificate.live (u, t)‖ ≤ certificate.budgetCertificate.budget := by
  have herror := certificate.budgetCertificate.error_le_budget hstate
  rw [certificate.errorEq] at herror
  rw [certificate.liveEqDefect]
  exact herror

end LocalCutoff.GraphTransform
