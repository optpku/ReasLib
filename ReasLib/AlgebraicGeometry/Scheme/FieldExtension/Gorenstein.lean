/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.Local
public import ReasLib.RingTheory.Gorenstein.Local

/-!
# Local Gorenstein rings and field extensions

This module re-exports local Noetherianity and stalk comparisons for
field-extension base change, including the residue-field comparison map.
It also re-exports the definition of a Gorenstein local ring as a Noetherian
local ring of finite injective dimension as a module over itself.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FieldExtension.Gorenstein

variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

end AlgebraicGeometry.FieldExtension.Gorenstein
