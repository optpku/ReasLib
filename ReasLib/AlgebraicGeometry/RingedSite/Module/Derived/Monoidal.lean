/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat.Coproduct
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.TermwiseFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The canonical derived tensor product on a commutative ringed site

This file assembles the K-flat localization model for derived module sheaves over a commutative
ring sheaf `O` on a site `J`. A general `RingedSite` has only a sheaf of possibly noncommutative
rings, so its module category does not carry this tensor product canonically. The public API is
therefore indexed by the canonical presentation `RingedSite.ofCommRingSheaf J O`.

The three localization conditions remain explicit proof boundaries: placeholder proofs of them
must not be installed globally because localization uses those proofs to choose functor and
inverse data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

set_option checkBinderAnnotations false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

namespace KFlat

namespace TermwiseFlat

end TermwiseFlat

end KFlat

end RingedSite.Hom.ModuleDerived
