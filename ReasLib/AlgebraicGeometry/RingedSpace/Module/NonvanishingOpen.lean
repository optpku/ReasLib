/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Nonvanishing Opens of Sections of Invertible Module Sheaves

This file upgrades the stalkwise nonvanishing locus of a section to its canonical open subset
and records the induced trivialization over that open.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open SheafOfModules.RingedSite
open scoped SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u})

/-- The morphism from the structure module induced by restricting a global section to `U`. -/
@[stacks 01CY "restricted section morphism"]
noncomputable abbrev sectionOverHom (ℒ : X.Modules) (s : ℒ.sections) (U : Opens X) :
    SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ ℒ.over U :=
  (ℒ.over U).unitHomEquiv.symm
    (SheafOfModules.pushforwardSections (𝟙 (X.ringCatSheaf.over U)) s)

section Nonvanishing

variable [∀ x : X, IsLocalRing (X.presheaf.stalk x)]

namespace SectionNonvanishing

end SectionNonvanishing

end Nonvanishing

end AlgebraicGeometry.RingedSpace
