module

public import ReasLib.Probability.Kernel.Trajectory

/-!
# The Pólya urn trajectory law

Starting with `n` balls, of which `k` are red, the urn returns each drawn ball
along with one additional ball of the same color. The state is the red count.
At step `i`, it increases by one with probability equal to the red count divided
by `n + i`, and otherwise stays fixed. The transition kernels define a path
probability measure whose finite restrictions agree with the iterated kernels.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public section

open Finset MeasureTheory MeasurableEquiv Preorder
open ProbabilityTheory.Kernel
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory.PolyaUrn

noncomputable section

/-- The state space at time `i`, represented by the finite set `{0, ..., n + i}`. -/
abbrev State (n : ℕ) (i : ℕ) := Fin (n + i + 1)

/-- The deterministic initial red-count state `k` at time `0`. -/
@[expose] def initialState (n k : ℕ) (hk : k ≤ n) : State n 0 :=
  ⟨k, Nat.lt_succ_of_le hk⟩

/-- The one-step state-space transition kernel of the Pólya urn from time `i` to time `i + 1`. -/
@[expose] def transitionKernel (n : ℕ) (hn : 0 < n) (i : ℕ) :
    Kernel (State n i) (State n (i + 1)) where
  toFun current :=
    let _ : NeZero (n + i : ℝ≥0∞) :=
      ⟨by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le hn (Nat.le_add_right n i))⟩
    let p : ℝ≥0∞ := ((current : ℕ) : ℝ≥0∞) / (n + i : ℝ≥0∞)
    p • Measure.dirac current.succ + (1 - p) • Measure.dirac current.castSucc
  measurable' := Measurable.of_discrete

/-- The stage-`i` transition kernel of the Pólya-urn trajectory, obtained from the state-space
kernel by reading the current count from the last coordinate of the prefix. -/
@[expose] def stepKernel (n : ℕ) (hn : 0 < n) (i : ℕ) :
    Kernel (Π j : Finset.Iic i, State n j) (State n (i + 1)) :=
  Kernel.comap
    (transitionKernel n hn i)
    (fun x : Π j : Finset.Iic i, State n j ↦ x ⟨i, mem_Iic.2 le_rfl⟩)
    (measurable_pi_apply (⟨i, mem_Iic.2 le_rfl⟩ : Finset.Iic i))

/-- The transition from a given red count is a mixture of the Dirac masses at the same count and
at the next count, with upward weight given by the fraction of red balls. -/
lemma transitionKernel_apply (n : ℕ) (hn : 0 < n) (i : ℕ)
    (current : State n i) :
    transitionKernel n hn i current =
      let p : ℝ≥0∞ := ((current : ℕ) : ℝ≥0∞) / (n + i : ℝ≥0∞)
      p • Measure.dirac current.succ + (1 - p) • Measure.dirac current.castSucc := by
  -- This is the explicit fiber formula encoded in the kernel definition.
  rfl

/-- The coefficient of the upward jump in the Pólya-urn transition
is bounded by `1`. -/
private lemma transitionWeight_le_one (n : ℕ) (hn : 0 < n) (i : ℕ)
    (current : State n i) :
    ((current : ℕ) : ℝ≥0∞) / (n + i : ℝ≥0∞) ≤ 1 := by
  -- The current red-ball count cannot exceed the total number of balls at time `i`.
  have hcurrent :
      ((current : ℕ) : ℝ≥0∞) ≤ (n + i : ℝ≥0∞) := by
    exact_mod_cast Nat.le_of_lt_succ current.2
  have hdenom_ne_zero : (n + i : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le hn (Nat.le_add_right n i))
  -- Dividing both numerator and denominator by the same positive finite quantity reduces to `1`.
  calc
    ((current : ℕ) : ℝ≥0∞) / (n + i : ℝ≥0∞) ≤
        (n + i : ℝ≥0∞) / (n + i : ℝ≥0∞) :=
      ENNReal.div_le_div_right hcurrent (n + i : ℝ≥0∞)
    _ = 1 := ENNReal.div_self hdenom_ne_zero (by simp)

/-- Every explicit two-point transition fiber has total mass `1`. -/
private lemma transitionFiber_measure_univ (n : ℕ) (hn : 0 < n) (i : ℕ)
    (current : State n i) :
    ((((current : ℕ) : ℝ≥0∞) / (n + i : ℝ≥0∞)) • Measure.dirac current.succ +
        (1 - (((current : ℕ) : ℝ≥0∞) / (n + i : ℝ≥0∞))) • Measure.dirac current.castSucc)
      Set.univ = 1 := by
  let p : ℝ≥0∞ := ((current : ℕ) : ℝ≥0∞) / (n + i : ℝ≥0∞)
  have hp_le_one : p ≤ 1 := by
    simpa [p] using transitionWeight_le_one n hn i current
  -- Both Dirac measures assign mass `1` to `Set.univ`, so only `p + (1 - p)` remains.
  simp [p, Measure.add_apply, Measure.smul_apply, add_tsub_cancel_of_le hp_le_one]

-- Proof sketch: for a current state `xᵢ`, the transition measure is supported on the two
-- states `xᵢ.castSucc` and `xᵢ.succ`. Its total mass is
-- `xᵢ / (n + i) + (1 - xᵢ / (n + i)) = 1`.
/-- Every row of the Pólya-urn state transition kernel is a probability measure. -/
instance isMarkovKernel_transitionKernel (n : ℕ) (hn : 0 < n) (i : ℕ) :
    IsMarkovKernel (transitionKernel n hn i) where
  isProbabilityMeasure current := by
    -- Rewrite the fiber as the explicit two-point transition measure.
    rw [transitionKernel_apply]
    refine ⟨?_⟩
    -- Its total mass is exactly the computation carried out in the helper lemma above.
    simpa using transitionFiber_measure_univ n hn i current

/-- The Pólya-urn kernel that reads the current count from a finite history is Markov. -/
instance isMarkovKernel_stepKernel (n : ℕ) (hn : 0 < n) (i : ℕ) :
    IsMarkovKernel (stepKernel n hn i) := by
  dsimp [stepKernel]
  infer_instance

section

variable (n k : ℕ) (hn : 0 < n) (hk : k ≤ n)

/-- The path-space law of Pólya's urn with `n > 0` initial balls, `k` of them
red, and reinforcement by returning the sampled ball together with one additional ball of the same
color. Here `Ωᵢ = {0, ..., n + i}` is represented by `Fin (n + i + 1)`. -/
@[expose] def trajectoryMeasure :
    Measure (∀ i : ℕ, State n i) :=
  trajMeasure (Measure.dirac (initialState n k hk)) (stepKernel n hn)

/-- The finite-dimensional law up to time `i`, obtained as the marginal of the full Pólya-urn
trajectory law on the first `i + 1` coordinates. -/
@[expose] def finiteLawUpTo (i : ℕ) :
    Measure (Π j : Finset.Iic i, State n j) :=
  (trajectoryMeasure n k hn hk).map (frestrictLe i)

/-- The Pólya-urn trajectory law is a probability measure. -/
instance isProbabilityMeasure_trajectoryMeasure :
    IsProbabilityMeasure (trajectoryMeasure n k hn hk) := by
  dsimp [trajectoryMeasure]
  infer_instance

/-- The finite-dimensional laws `Pᵢ` are the marginals of the full Pólya-urn trajectory law on the
first `i + 1` coordinates. -/
theorem finiteLawUpTo_eq_map_trajectoryMeasure
    (i : ℕ) :
    finiteLawUpTo n k hn hk i =
      (trajectoryMeasure n k hn hk).map (frestrictLe i) :=
  rfl

/-- The finite-dimensional marginal law agrees with the iterated kernel construction from
the deterministic initial state. -/
theorem finiteLawUpTo_eq_partialTraj_comp_initialMeasure
    (i : ℕ) :
    finiteLawUpTo n k hn hk i =
      (partialTraj (stepKernel n hn) 0 i) ∘ₘ
        (Measure.dirac (initialState n k hk)).map (piUnique (fun j : Iic 0 ↦ State n j)).symm :=
  ProbabilityTheory.Kernel.trajMeasure_map_frestrictLe (X := State n)
    (Measure.dirac (initialState n k hk)) (stepKernel n hn) i

end

end

end ProbabilityTheory.PolyaUrn
