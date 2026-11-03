/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.Quotient.Functoriality
public import ReasLib.CategoryTheory.Pro.Sequential.Shift

/-!
# Sequential pro-morphism classes from natural transformations

A natural transformation of inverse sequences determines a canonical common-refinement class.
Its comparison with actual pro-morphisms is exactly `Pro.lim.map`, and it is compatible with
identities, composition, and functorial postcomposition.
-/

@[expose] public section

open CategoryTheory

universe u v uD vD

namespace CategoryTheory.Pro.SequentialHom.Quotient

variable {C : Type u} [Category.{v} C]
variable {X Y : SequentialInverseSystem C}

end CategoryTheory.Pro.SequentialHom.Quotient
