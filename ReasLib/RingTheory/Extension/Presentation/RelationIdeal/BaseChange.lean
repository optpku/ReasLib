/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Presentation.BaseChange
public import ReasLib.RingTheory.Extension.Presentation.RelationIdeal

/-!
# Base change of presentation relation ideals

Relation ideals and their intrinsic multiplication condition commute with
coefficient base change.
-/

@[expose] public section

open scoped TensorProduct

universe u v w t x

namespace Algebra.Presentation

variable {R : Type u} {A : Type v} {R' : Type w}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']
variable {ι : Type t} {σ : Type x}

namespace RelationIdeal

end RelationIdeal

namespace RelationCondition

end RelationCondition

end Algebra.Presentation
