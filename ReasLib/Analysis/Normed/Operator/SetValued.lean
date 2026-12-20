/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import ReasLib.Analysis.SetValuedOperator

/-!
# Continuous linear maps as set-valued operators

A continuous linear map `T` defines a set-valued operator that sends each
`x` to the singleton `{T x}`. The construction applies the singleton
embedding to the underlying function.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 1.
-/

@[expose] public section

universe u v

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NormedField 𝕜]
variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

/-- The singleton-valued set-valued operator associated with a bounded linear map. This is the
singleton conversion `Function.toSetValuedOperator` applied to the underlying function. -/
abbrev toSetValuedOperator (T : X →L[𝕜] Y) : SetValuedOperator X Y :=
  Function.toSetValuedOperator T

end ContinuousLinearMap
