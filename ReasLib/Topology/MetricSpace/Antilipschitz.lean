module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Topology.MetricSpace.Antilipschitz

public section

open scoped NNReal

/-- For a surjection between pseudometric spaces with nonempty domain and antilipschitz
constant `K`, the selected right inverse `Function.invFun` is Lipschitz with constant `K`. -/
theorem AntilipschitzWith.lipschitzWith_invFun
    {α β : Type*} [Nonempty α] [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {K : ℝ≥0} (hf : AntilipschitzWith K f)
    (hsurj : Function.Surjective f) :
    LipschitzWith K (Function.invFun f) := by
  exact hf.to_rightInverse (Function.rightInverse_invFun hsurj)
