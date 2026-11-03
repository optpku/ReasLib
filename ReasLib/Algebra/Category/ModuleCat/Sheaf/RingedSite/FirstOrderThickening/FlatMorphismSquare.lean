/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.KernelMap

/-!
# Flat morphism squares of first-order thickenings

A flat morphism square is a commutative square of same-site first-order
thickenings along `f : O_B ⟶ O`, with both thickened maps
restricting to `f`, both pairs strict, both thickened maps flat, and an `O`-module
flat over `O_B`.

Strictness is epimorphicity of the pullback comparison
`(extendScalars (ringSheafMap f)).obj (ideal τ) ⟶ ideal π`, the
`extendRestrictHomEquiv` mate of the canonical adjunct kernel map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules
open SheafOfModules.ChangeOfRings
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

variable {OB' OB O' O : Sheaf J CommRingCat.{max u v}}

namespace FlatMorphismSquare

variable {O O_B O1' O2' OB1' OB2' : Sheaf J CommRingCat.{max u v}}
variable {f : O_B ⟶ O} {π1 : O1' ⟶ O} {π2 : O2' ⟶ O}
variable {τ1 : OB1' ⟶ O_B} {τ2 : OB2' ⟶ O_B}
variable [IsFirstOrderThickening π1] [IsFirstOrderThickening π2]
variable [IsFirstOrderThickening τ1] [IsFirstOrderThickening τ2]
variable [(restrictScalars (ringSheafMap f)).IsRightAdjoint]

end FlatMorphismSquare

end SheafOfModules.RingedSite.FirstOrderThickening
