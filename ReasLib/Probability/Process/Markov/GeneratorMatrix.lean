module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.Instances.NNReal.Lemmas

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
