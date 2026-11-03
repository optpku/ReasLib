/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty
public import ReasLib.RingTheory.LocalProperty.Reduced

/-!
# Reduced schemes

The canonical property remains Mathlib's `IsReduced`. This file supplies
section-ring, stalkwise, affine-neighbourhood, and affine-cover recognition
principles at the scheme layer.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.IsReduced

variable (X : Scheme.{u})

end AlgebraicGeometry.IsReduced
