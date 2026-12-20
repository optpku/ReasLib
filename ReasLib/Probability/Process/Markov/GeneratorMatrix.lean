/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Singleton generator matrices

A family of Markov transition kernels indexed by nonnegative time has a
singleton generator matrix when each entry is the right derivative at
time zero of the real transition mass from its row state to its column
singleton. `HasSingletonGeneratorMatrix.tendsto` extracts the
corresponding difference-quotient limit for a pair of states.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E]

/-- A family of kernels `κ` indexed by nonnegative time has singleton generator matrix `q`
if, for each pair of states `x, y`, the right derivative at time zero of the real transition
mass from `x` to the singleton `{y}` is `q x y`. -/
@[expose] def HasSingletonGeneratorMatrix
    (κ : NNReal → Kernel E E) (q : E → E → ℝ) : Prop :=
  ∀ x y : E,
    Filter.Tendsto
      (fun t : NNReal ↦ (((κ t) x).real {y} - ((κ 0) x).real {y}) / (t : ℝ))
      (nhdsWithin (0 : NNReal) (Set.Ioi 0)) (nhds (q x y))

/-- Each singleton transition mass has right derivative at time zero given by the
corresponding entry of the singleton generator matrix. -/
theorem HasSingletonGeneratorMatrix.tendsto
    {κ : NNReal → Kernel E E} {q : E → E → ℝ}
    (h : HasSingletonGeneratorMatrix κ q) (x y : E) :
    Filter.Tendsto
      (fun t : NNReal ↦ (((κ t) x).real {y} - ((κ 0) x).real {y}) / (t : ℝ))
      (nhdsWithin (0 : NNReal) (Set.Ioi 0)) (nhds (q x y)) :=
  h x y

end ProbabilityTheory
