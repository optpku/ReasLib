module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

/-- The space of all continuous real-valued paths on the nonnegative real half-line,
modeled as continuous maps on `NNReal` with the compact-open topology. -/
abbrev BrownianPathSpace : Type := C(NNReal, ℝ)
