/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Process.PathSpace.Borel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import ReasLib.MeasureTheory.Measure.Uniqueness
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Finite-dimensional marginals of continuous path laws

Evaluating a continuous real path at a fixed finite tuple of times
pushes its law forward to a probability measure on a finite real
product. Agreement on all such marginals implies agreement on the Borel
σ-algebra of path space. For each tuple the marginal map is continuous
in the weak topologies, since the tuple evaluation is continuous.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory
open scoped BrownianPathSpace

namespace BrownianPathSpace

-- Proof sketch: unfold `marginal`; it is defined as the
-- pushforward of `μ` by the path-evaluation map `ω ↦ (ω (times i))ᵢ`.
/-- Coercing the finite-dimensional marginal to a measure recovers the corresponding pushforward
measure. -/
theorem marginal_toMeasure (μ : ProbabilityMeasure BrownianPathSpace)
    {n : ℕ} (times : Fin (n + 1) → NNReal) :
    (marginal μ times : Measure (Fin (n + 1) → ℝ)) =
      (μ : Measure BrownianPathSpace).map (fun ω ↦ fun i ↦ ω (times i)) := by
  exact ProbabilityMeasure.toMeasure_map _ _

/-- Equality of all finite-dimensional marginals forces equality of the
finite-coordinate pushforwards indexed by a nonempty finset of times. -/
private theorem map_restrict_eq_of_marginals_eq
    {P Q : ProbabilityMeasure BrownianPathSpace}
    (h :
      ∀ {n : ℕ} (times : Fin (n + 1) → NNReal),
        marginal P times =
          marginal Q times)
    {I : Finset NNReal} (hI : I.Nonempty) :
    (P : Measure BrownianPathSpace).map (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) =
      (Q : Measure BrownianPathSpace).map (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) := by
  classical
  let e : Fin ((I.card - 1) + 1) ≃ I :=
    (Fintype.equivFinOfCardEq
      (show Fintype.card I = ((I.card - 1) + 1) by
        simpa using (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 hI)).symm)).symm
  let times : Fin ((I.card - 1) + 1) → NNReal := fun i ↦ (e i : NNReal)
  let f : BrownianPathSpace → Fin ((I.card - 1) + 1) → ℝ := fun ω i ↦ ω (times i)
  let eπ : (Fin ((I.card - 1) + 1) → ℝ) ≃ᵐ (I → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e
  have hf : Measurable f := by
    -- The enumerated coordinate tuple is measurable coordinatewise.
    exact measurable_pi_lambda _ fun i ↦ (continuous_eval_const (times i)).measurable
  have hfin : (P : Measure BrownianPathSpace).map f = (Q : Measure BrownianPathSpace).map f := by
    -- Rewrite the chosen enumeration as a finite-dimensional distribution.
    simpa only [marginal_toMeasure, f]
      using congrArg
        ((↑) :
          ProbabilityMeasure (Fin ((I.card - 1) + 1) → ℝ) →
            Measure (Fin ((I.card - 1) + 1) → ℝ))
        (h times)
  have hcomp :
      eπ ∘ f =
        fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ) := by
    -- The measurable equivalence merely reindexes the same finite tuple of coordinates.
    funext ω i
    change eπ (f ω) i = ω i
    simpa only [eπ, Equiv.apply_symm_apply, f, times] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ ℝ) e (f ω) (e.symm i))
  calc
    (P : Measure BrownianPathSpace).map (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ))
      = ((P : Measure BrownianPathSpace).map f).map eπ := by
          rw [Measure.map_map eπ.measurable hf]
          simp [hcomp]
    _ = ((Q : Measure BrownianPathSpace).map f).map eπ := by
          exact congrArg
            (fun m : Measure (Fin ((I.card - 1) + 1) → ℝ) ↦
              m.map eπ)
            hfin
    _ = (Q : Measure BrownianPathSpace).map (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) := by
          rw [Measure.map_map eπ.measurable hf]
          simp [hcomp]

/-- Finite restriction maps on the path space are measurable. -/
private theorem measurable_finsetRestrict (I : Finset NNReal) :
    Measurable (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) := by
  -- Each restricted coordinate is an evaluation map at a deterministic time.
  exact measurable_pi_lambda _ fun i ↦ (continuous_eval_const (i : NNReal)).measurable

/-- Equality of all finite-dimensional marginals determines the whole
law on `C([0, ∞), ℝ)`. -/
theorem eq_of_marginals_eq
    {P Q : ProbabilityMeasure BrownianPathSpace}
    (h :
      ∀ {n : ℕ} (times : Fin (n + 1) → NNReal),
        marginal P times =
          marginal Q times) :
    P = Q := by
  classical
  let E : Set (Set BrownianPathSpace) :=
    Set.preimage ((↑) : BrownianPathSpace → NNReal → ℝ) '' measurableCylinders (fun _ : NNReal ↦ ℝ)
  have hA : borel BrownianPathSpace = MeasurableSpace.generateFrom E := by
    -- Pull back the product σ-algebra along the coordinate inclusion.
    rw [← continuousPathSpace_comap_pi_eq_borel,
      ← (generateFrom_measurableCylinders :
        MeasurableSpace.generateFrom (measurableCylinders (fun _ : NNReal ↦ ℝ)) =
          MeasurableSpace.pi),
      MeasurableSpace.comap_generateFrom]
  have hE : IsPiSystem E := by
    exact isPiSystem_measurableCylinders.comap ((↑) : BrownianPathSpace → NNReal → ℝ)
  have hPQ : (P : Measure BrownianPathSpace) = (Q : Measure BrownianPathSpace) := by
    -- Equality on the generating cylinder `π`-system extends to the whole Borel `σ`-algebra.
    refine Measure.ext_of_generateFrom_of_probability hA hE ?_
    intro t ht
    rcases ht with ⟨u, hu, rfl⟩
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders u).1 hu
    by_cases hI : I.Nonempty
    · have hmap := map_restrict_eq_of_marginals_eq h hI
      have hmap_apply_P :
          (P : Measure BrownianPathSpace).map (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) S =
            (P : Measure BrownianPathSpace) ((fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) ⁻¹' S) :=
        Measure.map_apply (measurable_finsetRestrict I) hS
      have hmap_apply_Q :
          (Q : Measure BrownianPathSpace).map (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) S =
            (Q : Measure BrownianPathSpace) ((fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) ⁻¹' S) :=
        Measure.map_apply (measurable_finsetRestrict I) hS
      rw [show ((↑) : BrownianPathSpace → NNReal → ℝ) ⁻¹' cylinder I S =
          (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) ⁻¹' S by
            rfl,
        ← hmap_apply_P,
        hmap,
        hmap_apply_Q]
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      subst hI0
      have : Subsingleton ((i : (∅ : Finset NNReal)) → ℝ) := inferInstance
      rcases Set.eq_empty_or_nonempty S with hSempty | hSnonempty
      · simp [hSempty]
      · have hSuniv : S = Set.univ := Subsingleton.eq_univ_of_nonempty hSnonempty
        simp [hSuniv]
  exact ProbabilityMeasure.toMeasure_injective hPQ

/-- For a fixed finite tuple of observation times, the marginal depends continuously on
the path law in the weak topologies. The tuple evaluation is continuous coordinatewise. -/
theorem continuous_marginal {n : ℕ} (times : Fin (n + 1) → NNReal) :
    Continuous (fun μ : ProbabilityMeasure BrownianPathSpace ↦ marginal μ times) := by
  exact ProbabilityMeasure.continuous_map
    (continuous_pi fun i ↦ continuous_eval_const (times i))

end BrownianPathSpace
