/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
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
alias marginal_toMeasure := _root_.BrownianPathSpace.toMeasure_marginal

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
    exact Measurable.of_eval fun i ↦ (continuous_eval_const (times i)).measurable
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
  exact Measurable.of_eval fun i ↦ (continuous_eval_const (i : NNReal)).measurable

/-- Equality of all finite-dimensional marginals determines the whole
law on `C([0, ∞), ℝ)`. -/
theorem eq_of_marginals_eq
    {P Q : ProbabilityMeasure BrownianPathSpace}
    (h :
      ∀ {n : ℕ} (times : Fin (n + 1) → NNReal),
        marginal P times =
          marginal Q times) :
    P = Q :=
  ext_probabilityMeasure h

/-- For a fixed finite tuple of observation times, the marginal depends continuously on
the path law in the weak topologies. The tuple evaluation is continuous coordinatewise. -/
theorem continuous_marginal {n : ℕ} (times : Fin (n + 1) → NNReal) :
    Continuous (fun μ : ProbabilityMeasure BrownianPathSpace ↦ marginal μ times) := by
  exact ProbabilityMeasure.continuous_map
    (continuous_pi fun i ↦ continuous_eval_const (times i))

end BrownianPathSpace
