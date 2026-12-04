/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Over
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization

/-!
# Internal Hom in derived categories of modules on a ringed site

This module re-exports the ingredients for derived internal Hom. These include internal
Hom for sheaves of modules, tensor exactness, and the closed monoidal structure on
cochain complexes. It also re-exports K-injective replacement and localization of
the derived module category to slice sites.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.RingedSiteDerived

noncomputable section

universe u v

namespace RingedSite.Hom.ModuleDerived.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O : Sheaf J CommRingCat.{max u v}}

end RingedSite.Hom.ModuleDerived.InternalHom
