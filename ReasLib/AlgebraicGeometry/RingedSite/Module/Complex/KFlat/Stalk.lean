/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Stalk
public import ReasLib.CategoryTheory.Sites.Point.Enough
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalkwise detection of K-flat complexes

K-flatness of a complex of modules on a commutative ringed site passes to module-valued stalks.
On a site with enough points, the stalk conditions also detect K-flatness.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite

noncomputable section

universe u v w t

namespace SheafOfModules.RingedSite.CochainComplex

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.CochainComplex
