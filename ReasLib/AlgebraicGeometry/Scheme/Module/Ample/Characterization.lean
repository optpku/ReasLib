/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import Mathlib.CategoryTheory.Subobject.Lattice
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.CategoryTheory.Subobject.Image
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.SectionRingProj.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Localization.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen.Basis
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FiniteTypeGeneration

/-!
# Characterizations of ample invertible modules

This file relates ampleness to the section-ring morphism, bases of nonvanishing opens,
generation by negative powers, and global generation of sufficiently positive twists.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
