/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.Sheaves.Sheafify
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of module sheafification

This file owns the canonical comparison between the stalk of a module presheaf and the stalk of
its sheafification over a fixed sheaf of commutative rings.  The inverse is defined through the
sheafification and stalk-skyscraper Hom equivalences, rather than extracted from an `IsIso`
instance.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u})
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sheafification of module presheaves over the fixed commutative-ring sheaf `R`. -/
@[stacks 0D09 "module sheafification functor"]
noncomputable def moduleSheafificationFunctor :
    PresheafOfModules (ringSheafOfComm R).obj ⥤
      SheafOfModules (ringSheafOfComm R) :=
  PresheafOfModules.sheafification (𝟙 (ringSheafOfComm R).obj)

end TopCat.Sheaf
