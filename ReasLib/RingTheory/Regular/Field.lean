/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.GeometricRegularity.Equiv
public import ReasLib.FieldTheory.Separable.Generated
public import ReasLib.RingTheory.Regular.BaseChange
public import ReasLib.RingTheory.Regular.Fiber
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Regular maps from fields

@stack 07BZ
@stack 07EQ

This module relates geometric regularity and separability to the regularity of
the canonical structure map from a field.
-/

namespace RingHom.Regular

universe u v

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]

section

variable {K : Type v} [Field K] [Algebra k K]

end

end RingHom.Regular

namespace Algebra.IsGeometricallyRegular

universe u v

end Algebra.IsGeometricallyRegular
