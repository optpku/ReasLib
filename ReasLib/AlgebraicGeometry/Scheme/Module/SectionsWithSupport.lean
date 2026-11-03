/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Retrocompact
public import ReasLib.RingTheory.Module.Support.IdealPower
public import ReasLib.RingTheory.Support.Cyclic

/-!
# Sections with support in a closed subset

This file specializes the closed-support kernel of a sheaf of modules to schemes and records its
affine ideal-power description and quasicoherence.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

open SheafOfModules.ClosedSubset.SectionsWithSupport

/-- The module sheaf of sections of `ℱ` whose restriction to the open complement of `Z`
vanishes. -/
abbrev sectionsWithSupportIn (Z : TopologicalSpace.Closeds X) (ℱ : X.Modules) : X.Modules :=
  object X.ringCatSheaf Z ℱ

/-- The canonical inclusion of sections supported in `Z` into the ambient module sheaf. -/
abbrev sectionsWithSupportInι (Z : TopologicalSpace.Closeds X) (ℱ : X.Modules) :
    sectionsWithSupportIn Z ℱ ⟶ ℱ :=
  inclusion X.ringCatSheaf Z ℱ

end AlgebraicGeometry.Scheme.Modules
