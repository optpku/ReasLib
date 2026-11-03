/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.Pointwise

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.CycleGroup

universe u

variable {X : Scheme.{u}} (d : X → ℤ) (k : ℤ)

/- The degree-zero coefficient presentation of cycles supported on the weight-`k` locus. -/

#check (AlgebraicGeometry.CycleGroup.Pointwise.mem_locallyFinite_iff :
  ∀ n : Pointwise.Coefficients d k, n ∈ Pointwise.locallyFinite d k ↔
    Pointwise.IsLocallyFinite n)

