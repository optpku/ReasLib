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

/-!
# Imports for differential graded algebras in de Rham theory

This module collects the cup product and derived pushforward setting for
relative de Rham theory. It re-exports the presentation of differential graded
algebra sheaves as monoid objects in cochain complexes, together with the
symmetric monoidal structure on their homotopy categories.
-/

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
