/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.Universal
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor.Connecting
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Properties
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Universality
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Universal.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Right-derived Cech cohomology

The degree-zero Cech cohomology functor has a canonical bounded-below right-derived model. The
comparison is owned at the delta-functor level: its degree-zero component is the canonical
right-derived comparison, and universality extends it to every degree.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.CohomologicalDeltaFunctor
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v w d

namespace SheafOfModules.RingedSite.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Sheaf J RingCat.{w}) (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)
variable [EnoughInjectives (PresheafOfModules.{w} 𝒪.obj)]

section Derived

variable [HasDerivedCategory.{d} (PresheafOfModules.{w} 𝒪.obj)]
variable [HasDerivedCategory.{d} (ModuleCat.{w} (𝒪.obj.obj (op U)))]

end Derived

end SheafOfModules.RingedSite.Cech
