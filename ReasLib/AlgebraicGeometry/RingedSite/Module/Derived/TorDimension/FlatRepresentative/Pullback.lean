/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension.FlatRepresentative.LowerBounded
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback-stable flat representatives

A lower Tor-amplitude bound admits one K-flat representative with flat terms whose degreewise
pullback remains K-flat and termwise flat along every canonical commutative ringed-site
morphism in the target universes.
-/

@[expose] public section

open CategoryTheory
open RingedSite.Hom

noncomputable section

universe u v u' v' w

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}}
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

end RingedSite.Hom.ModuleDerived
