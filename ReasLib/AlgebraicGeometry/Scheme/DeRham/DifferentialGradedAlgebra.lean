/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra.Monoid
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonObj ComplexShape
open RingedSite.Hom SheafOfModules.RingedSite
open SheafOfModules.RingedSite.DeRham

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

open DerivedPushforward

variable {X S : Scheme.{u}} (p : X ⟶ S)

-- Local instance justification (defeq pin): the conditional localization formulas use the canonical coefficient-site derived category already fixed by moduleLocalization.

end AlgebraicGeometry.Scheme.DeRham
