/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Lipschitz right inverses of antilipschitz maps

For a surjective map between pseudometric spaces with nonempty domain,
`Function.invFun` chooses a preimage of each point. An antilipschitz bound
with constant `K` controls the distance between two chosen preimages by
`K` times the distance between their images. The resulting right inverse
is therefore Lipschitz with the same constant.
-/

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
