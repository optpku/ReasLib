/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Crystalline.Pushforward.Evaluation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Crystal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Interfaces for crystalline higher direct images

This module groups the interfaces for right-derived direct image on ringed
sites, evaluation of crystalline pushforwards, and restriction of modules to
localized sites. It also reexports crystals of modules and the scheme-morphism
classes for finite type, quasi-compactness and quasi-separatedness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Crystalline
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Evaluation

end AlgebraicGeometry.Scheme.Crystalline.Evaluation

