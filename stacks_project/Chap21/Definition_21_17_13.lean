/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
import StacksCheckRecall

@[expose] public section

/- Definition 21.17.13 (06YU): for a fixed object `F` of the derived category of module sheaves
on a commutative ringed site, `DerivedTensor.Right.functor F` is the exact functor
`K ↦ K ⊗ᴸ F`.  Its counit records the total-left-derived universal property. -/

open CategoryTheory ComplexShape

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

end RingedSite.Hom.ModuleDerived

end
