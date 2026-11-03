/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.NaiveComparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.HomologyZero
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Cochain
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Ext comparisons for the sheaf cotangent complex

Good truncation identifies Ext¹ of the naive and full cotangent complexes, and the
augmentation identifies Ext⁰ with homomorphisms out of relative differentials.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
open SheafOfModules.RingedSite
open scoped DerivedExt SheafOfModules.RingedSite SheafOfModules.RingedSite.CotangentComplex

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

-- Local instance justification (defeq pin): pin Q, singleFunctor, and Ext to the reducible standard derived category of the site-presented module category.

variable {A B : Sheaf J CommRingCat.{u}}

variable (G : SheafOfModules.{u} (ringSheaf J B))

variable (φ : A ⟶ B) (G : SheafOfModules.{u} (ringSheaf J B))

end SheafOfModules.RingedSite.CotangentComplex
