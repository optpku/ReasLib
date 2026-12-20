/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import ReasLib.Probability.FiniteDimensionalLaws
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Convergence of finite-dimensional distributions

Finite-dimensional convergence requires convergence in distribution of the
process evaluations at every finite tuple of nonnegative times.
Weak convergence of the laws on the finite set of sampled times implies
convergence for any tuple with those times, including repeats. Conversely,
convergence for the tuple listing a finite set in increasing order gives
convergence of the laws indexed by the set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace ProbabilityTheory

universe u v w

variable {E : Type u} [TopologicalSpace E] [SecondCountableTopology E]
variable [MeasurableSpace E] [OpensMeasurableSpace E]
variable {Ω : ℕ → Type v} [∀ n : ℕ, MeasurableSpace (Ω n)]
variable {Ω' : Type w} [MeasurableSpace Ω']

/-- The finite-dimensional distributions of `Xn` under `μ` converge to those of `X` under
`ν` when the ordered evaluations converge in distribution for every finite tuple of nonnegative
real times. -/
@[expose] def tendstoFiniteDimensionalDistributions
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω')
    (Xn : (n : ℕ) → NNReal → Ω n → E) (X : NNReal → Ω' → E) : Prop :=
  ∀ k : ℕ, ∀ times : Fin k → NNReal,
    TendstoInDistribution
      (fun n ↦ finiteDimensionalEvaluation (Xn n) times) atTop
      (finiteDimensionalEvaluation X times)
      (fun n ↦ (μ n : Measure (Ω n))) (ν : Measure Ω')

scoped notation:50 "(" μ ", " Xn ")" " ⟶[fdd] " "(" ν ", " X ")" =>
  tendstoFiniteDimensionalDistributions μ ν Xn X

/-- Finite-dimensional-distribution convergence yields convergence in distribution of each fixed
finite time tuple. -/
theorem tendstoInDistribution_of_tendstoFiniteDimensionalDistributions
    {μ : (n : ℕ) → ProbabilityMeasure (Ω n)} {ν : ProbabilityMeasure Ω'}
    {Xn : (n : ℕ) → NNReal → Ω n → E} {X : NNReal → Ω' → E}
    (h : (μ, Xn) ⟶[fdd] (ν, X)) {k : ℕ} (times : Fin k → NNReal) :
    TendstoInDistribution
      (fun n ↦ finiteDimensionalEvaluation (Xn n) times) atTop
      (finiteDimensionalEvaluation X times)
      (fun n ↦ (μ n : Measure (Ω n))) (ν : Measure Ω') :=
  h k times

/-- Weak convergence of the laws restricted to the finite set of sampled times implies
convergence in distribution of the tuple, with its original order and repetitions. -/
theorem finiteDimensionalEvaluation_tendsto_of_restrictLaw
    (PZ : (n : ℕ) → ProbabilityMeasure (Ω n))
    (P : ProbabilityMeasure Ω')
    (Xn : (n : ℕ) → NNReal → Ω n → E)
    (X : NNReal → Ω' → E)
    (hXn_meas : ∀ n : ℕ, ∀ t : NNReal, Measurable (Xn n t))
    (hX_meas : ∀ t : NNReal, Measurable (X t))
    {k : ℕ} (times : Fin k → NNReal)
    (hrestrict :
      Tendsto
        (fun n ↦
          ProbabilityMeasure.mapAEMeasurable
            (PZ n)
            ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦
                hXn_meas n (t : NNReal)).aemeasurable))
        atTop
        (𝓝 (ProbabilityMeasure.mapAEMeasurable
          P
          ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦
              hX_meas (t : NNReal)).aemeasurable)))) :
    TendstoInDistribution
      (fun n ↦ finiteDimensionalEvaluation (Xn n) times) atTop
      (finiteDimensionalEvaluation X times)
      (fun n ↦ (PZ n : Measure (Ω n))) (P : Measure Ω') := by
  let restrictEval : Ω' → ↥(Finset.univ.image times) → E := fun ω t ↦ X t ω
  let restrictEval_n : (n : ℕ) → Ω n → ↥(Finset.univ.image times) → E := fun n ω t ↦ Xn n t ω
  let orderMap : (↥(Finset.univ.image times) → E) → Fin k → E :=
    fun x i ↦ x ⟨times i, Finset.mem_image_of_mem times (Finset.mem_univ i)⟩
  have horder_cont : Continuous orderMap := by
    -- Proof comment: the tuple-order map just reads finitely many coordinates from the canonical
    -- restriction law, so continuity is coordinatewise.
    refine continuous_pi fun i ↦ ?_
    simpa [orderMap] using
      (continuous_apply
        (i := (⟨times i, Finset.mem_image_of_mem times (Finset.mem_univ i)⟩ : ↥(Finset.univ.image times))))
  have horder_meas : Measurable orderMap :=
    Measurable.of_eval fun i ↦
      measurable_pi_apply
        (⟨times i, Finset.mem_image_of_mem times (Finset.mem_univ i)⟩ : ↥(Finset.univ.image times))
  have hEval_meas_n :
      ∀ n : ℕ, AEMeasurable (finiteDimensionalEvaluation (Xn n) times) (PZ n) := by
    intro n
    refine (Measurable.of_eval fun i ↦ ?_).aemeasurable
    exact hXn_meas n (times i)
  have hEval_meas : AEMeasurable (finiteDimensionalEvaluation X times) P := by
    refine (Measurable.of_eval fun i ↦ ?_).aemeasurable
    exact hX_meas (times i)
  have hrestrict_map :
      Tendsto
        (fun n ↦
          ProbabilityMeasure.mapAEMeasurable
            (ProbabilityMeasure.mapAEMeasurable (PZ n)
              ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦ hXn_meas n (t : NNReal)).aemeasurable))
            horder_meas.aemeasurable)
        atTop
        (𝓝 (ProbabilityMeasure.mapAEMeasurable
          (ProbabilityMeasure.mapAEMeasurable P
            ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦ hX_meas (t : NNReal)).aemeasurable))
          horder_meas.aemeasurable)) := by
    -- Proof comment: weak convergence is stable under continuous pushforward by the tuple-order
    -- map.
    refine ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr fun g ↦ ?_
    convert! (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hrestrict)
      (g.compContinuous ⟨orderMap, horder_cont⟩) <;>
      simp only [ProbabilityMeasure.toMeasure_map, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk] <;>
      exact lintegral_map (ENNReal.continuous_coe.comp g.continuous).measurable horder_meas
  have htuple_n :
      ∀ n : ℕ,
        ProbabilityMeasure.mapAEMeasurable (PZ n) (hEval_meas_n n) =
          ProbabilityMeasure.mapAEMeasurable
            (ProbabilityMeasure.mapAEMeasurable (PZ n)
              ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦ hXn_meas n (t : NNReal)).aemeasurable))
            horder_meas.aemeasurable := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change
      (PZ n : Measure (Ω n)).map (finiteDimensionalEvaluation (Xn n) times) =
        ((PZ n : Measure (Ω n)).map (restrictEval_n n)).map orderMap
    -- Proof comment: the ordered tuple is the coordinate-readout of the restricted evaluation map.
    rw [AEMeasurable.map_map_of_aemeasurable horder_meas.aemeasurable
      ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦ hXn_meas n (t : NNReal)).aemeasurable)]
    rw [finiteDimensionalEvaluation_eq_restrict_comp]
    rfl
  have htuple :
      ProbabilityMeasure.mapAEMeasurable P hEval_meas =
        ProbabilityMeasure.mapAEMeasurable
          (ProbabilityMeasure.mapAEMeasurable P
            ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦ hX_meas (t : NNReal)).aemeasurable))
          horder_meas.aemeasurable := by
    apply ProbabilityMeasure.toMeasure_injective
    change
      (P : Measure Ω').map (finiteDimensionalEvaluation X times) =
        ((P : Measure Ω').map restrictEval).map orderMap
    -- Proof comment: the limit tuple law is the same coordinate-readout of the restricted
    -- evaluation map.
    rw [AEMeasurable.map_map_of_aemeasurable horder_meas.aemeasurable
      ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦ hX_meas (t : NNReal)).aemeasurable)]
    rw [finiteDimensionalEvaluation_eq_restrict_comp]
    rfl
  have htuple_n_fun :
      (fun n ↦ ProbabilityMeasure.mapAEMeasurable (PZ n) (hEval_meas_n n)) =
        fun n ↦
          ProbabilityMeasure.mapAEMeasurable
            (ProbabilityMeasure.mapAEMeasurable (PZ n)
              ((Measurable.of_eval fun t : ↥(Finset.univ.image times) ↦ hXn_meas n (t : NNReal)).aemeasurable))
            horder_meas.aemeasurable := by
    -- Proof comment: identify the whole sequence of tuple laws with the sequence of pushed-forward
    -- restriction laws coordinatewise.
    funext n
    exact htuple_n n
  refine ⟨hEval_meas_n, hEval_meas, ?_⟩
  -- Proof comment: rewrite the pushed-forward tuple laws through the canonical restriction laws
  -- and transport the already-proved restriction-law convergence.
  change
    Tendsto
      (fun n ↦ ProbabilityMeasure.mapAEMeasurable (PZ n) (hEval_meas_n n))
      atTop
      (𝓝 (ProbabilityMeasure.mapAEMeasurable P hEval_meas))
  simpa [htuple_n_fun, htuple] using hrestrict_map

omit [TopologicalSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
/-- Reindexing the evaluations at the sorted elements of `J` gives the restriction to `J`. -/
private lemma orderedTimeRestriction_eq_restrict
    (J : Finset NNReal) (y : NNReal → E) :
    let e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv
    let t : Fin J.card → NNReal := fun i ↦ J.orderEmbOfFin rfl i
    (MeasurableEquiv.piCongrLeft (fun _ : J ↦ E) e) (fun i ↦ y (t i)) = J.restrict y := by
  -- Proof comment: the order isomorphism `Fin J.card ≃ J` turns the sorted tuple coordinates back
  -- into the canonical finite restriction map on `J`.
  dsimp
  funext j
  have hindex :
      J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm j) = j.1 := by
    exact congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply j)
  change
    (Equiv.piCongrLeft (fun _ : J ↦ E) ((J.orderIsoOfFin rfl).toEquiv)
        (fun i ↦ y (J.orderEmbOfFin rfl i)) j) = J.restrict y j
  rw [Equiv.piCongrLeft_apply, ← heq_iff_eq, eqRec_heq_iff]
  exact heq_of_eq (congrArg y hindex)

/-- Weak convergence of the laws of the sorted evaluations on `J` implies weak convergence
of the restriction laws on `J`. -/
theorem restrictLawTendsto_of_orderedTupleTendsto
    (PZ : (n : ℕ) → ProbabilityMeasure (Ω n))
    (P : ProbabilityMeasure Ω')
    (Xn : (n : ℕ) → NNReal → Ω n → E)
    (X : NNReal → Ω' → E)
    (hXn_meas : ∀ n : ℕ, ∀ t : NNReal, Measurable (Xn n t))
    (hX_meas : ∀ t : NNReal, Measurable (X t))
    (J : Finset NNReal)
    (hordered :
      let orderedTimes : Fin J.card → NNReal := fun i ↦ J.orderEmbOfFin rfl i
      Tendsto
        (fun n ↦
          ProbabilityMeasure.mapAEMeasurable
            (PZ n)
            ((Measurable.of_eval fun i : Fin J.card ↦
                hXn_meas n (orderedTimes i)).aemeasurable))
        atTop
        (𝓝 (ProbabilityMeasure.mapAEMeasurable
          P
          ((Measurable.of_eval fun i : Fin J.card ↦
              hX_meas (orderedTimes i)).aemeasurable)))) :
    Tendsto
      (fun n ↦
        ProbabilityMeasure.mapAEMeasurable
          (PZ n)
          ((Measurable.of_eval fun t : ↥J ↦
              hXn_meas n (t : NNReal)).aemeasurable))
      atTop
      (𝓝 (ProbabilityMeasure.mapAEMeasurable
        P
        ((Measurable.of_eval fun t : ↥J ↦
            hX_meas (t : NNReal)).aemeasurable))) := by
  let e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv
  let orderedTimes : Fin J.card → NNReal := fun i ↦ J.orderEmbOfFin rfl i
  let reindex : (Fin J.card → E) → J → E :=
    MeasurableEquiv.piCongrLeft (fun _ : J ↦ E) e
  have hreindex_cont : Continuous reindex := by
    -- Proof comment: reindexing a finite tuple only permutes coordinates, so it is continuous.
    refine continuous_pi fun j ↦ ?_
    rcases j with ⟨j, hj⟩
    have hcoord :
        (fun a : Fin J.card → E ↦ reindex a ⟨j, hj⟩) =
          fun a : Fin J.card → E ↦ a (e.symm ⟨j, hj⟩) := by
      funext a
      change (Equiv.piCongrLeft (fun _ : J ↦ E) e a ⟨j, hj⟩) = a (e.symm ⟨j, hj⟩)
      rw [Equiv.piCongrLeft_apply]
      simp
    rw [hcoord]
    exact continuous_apply (e.symm ⟨j, hj⟩)
  have hreindex_meas : Measurable reindex :=
    (MeasurableEquiv.piCongrLeft (fun _ : J ↦ E) e).measurable
  have hrewrite_n :
      ∀ n : ℕ,
        ProbabilityMeasure.mapAEMeasurable
          (ProbabilityMeasure.mapAEMeasurable
            (PZ n)
            ((Measurable.of_eval fun i : Fin J.card ↦
                hXn_meas n (orderedTimes i)).aemeasurable))
          hreindex_meas.aemeasurable =
        ProbabilityMeasure.mapAEMeasurable
          (PZ n)
          ((Measurable.of_eval fun t : J ↦
              hXn_meas n (t : NNReal)).aemeasurable) := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change
      ((PZ n : Measure (Ω n)).map (fun ω i ↦ Xn n (orderedTimes i) ω)).map reindex =
        (PZ n : Measure (Ω n)).map (fun ω (t : J) ↦ Xn n (t : NNReal) ω)
    rw [AEMeasurable.map_map_of_aemeasurable hreindex_meas.aemeasurable
      ((Measurable.of_eval fun i : Fin J.card ↦
          hXn_meas n (orderedTimes i)).aemeasurable)]
    -- Proof comment: `orderedTimeRestriction_eq_restrict` identifies the reindexed ordered tuple
    -- with the canonical restriction map coordinatewise.
    have hcomp :
        reindex ∘ (fun ω i ↦ Xn n (orderedTimes i) ω) =
          fun ω (t : J) ↦ Xn n (t : NNReal) ω := by
      funext ω
      simpa [reindex, orderedTimes, Finset.restrict_def] using
        (orderedTimeRestriction_eq_restrict J (fun t ↦ Xn n t ω))
    rw [hcomp]
  have hrewrite :
      ProbabilityMeasure.mapAEMeasurable
        (ProbabilityMeasure.mapAEMeasurable
          P
          ((Measurable.of_eval fun i : Fin J.card ↦
              hX_meas (orderedTimes i)).aemeasurable))
        hreindex_meas.aemeasurable =
      ProbabilityMeasure.mapAEMeasurable
        P
        ((Measurable.of_eval fun t : J ↦
            hX_meas (t : NNReal)).aemeasurable) := by
    apply ProbabilityMeasure.toMeasure_injective
    change
      ((P : Measure Ω').map (fun ω i ↦ X (orderedTimes i) ω)).map reindex =
        (P : Measure Ω').map (fun ω (t : J) ↦ X (t : NNReal) ω)
    rw [AEMeasurable.map_map_of_aemeasurable hreindex_meas.aemeasurable
      ((Measurable.of_eval fun i : Fin J.card ↦
          hX_meas (orderedTimes i)).aemeasurable)]
    -- Proof comment: the same reindexing identity converts the limit ordered tuple law into the
    -- target restriction law.
    have hcomp :
        reindex ∘ (fun ω i ↦ X (orderedTimes i) ω) =
          fun ω (t : J) ↦ X (t : NNReal) ω := by
      funext ω
      simpa [reindex, orderedTimes, Finset.restrict_def] using
        (orderedTimeRestriction_eq_restrict J (fun t ↦ X t ω))
    rw [hcomp]
  have hmap :
      Tendsto
        (fun n ↦
          ProbabilityMeasure.mapAEMeasurable
            (ProbabilityMeasure.mapAEMeasurable
              (PZ n)
              ((Measurable.of_eval fun i : Fin J.card ↦
                  hXn_meas n (orderedTimes i)).aemeasurable))
            hreindex_meas.aemeasurable)
        atTop
        (𝓝 (ProbabilityMeasure.mapAEMeasurable
          (ProbabilityMeasure.mapAEMeasurable
            P
            ((Measurable.of_eval fun i : Fin J.card ↦
                hX_meas (orderedTimes i)).aemeasurable))
          hreindex_meas.aemeasurable)) := by
    -- Proof comment: weak convergence is preserved under the continuous finite-coordinate
    -- reindexing map.
    refine ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr fun g ↦ ?_
    convert! (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hordered)
      (g.compContinuous ⟨reindex, hreindex_cont⟩) <;>
      simp only [ProbabilityMeasure.toMeasure_map, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk] <;>
      exact lintegral_map (ENNReal.continuous_coe.comp g.continuous).measurable hreindex_meas
  -- Proof comment: rewrite both sides of the pushed-forward convergence by the explicit
  -- reindexing identities.
  simpa [hrewrite_n, hrewrite] using hmap

end ProbabilityTheory
