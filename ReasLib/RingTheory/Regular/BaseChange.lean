/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.GeometricRegularity.EssFiniteType
public import ReasLib.RingTheory.Regular.RingMap
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Base change of regular ring maps

@stack 07C1
-/

open scoped TensorProduct

namespace RingHom.Regular

universe u v w

variable {R : Type u} {R' : Type v} {Λ : Type w}
variable [CommRing R] [CommRing R'] [CommRing Λ]
variable [Algebra R Λ] [Algebra R R'] [Algebra.EssFiniteType R R']

end RingHom.Regular
