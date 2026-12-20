/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Continuous real path space

`BrownianPathSpace` is the space of continuous real-valued functions
on the nonnegative time axis. It carries the compact-open topology,
so convergence is uniform on every compact time interval.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

@[expose] public section

/-- The space of all continuous real-valued paths on the nonnegative real half-line,
modeled as continuous maps on `NNReal` with the compact-open topology. -/
abbrev BrownianPathSpace : Type := C(NNReal, ℝ)
