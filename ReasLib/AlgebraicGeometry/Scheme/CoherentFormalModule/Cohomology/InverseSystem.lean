/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Category
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction

/-!
# Imports for cohomology of formal inverse systems

This module gathers the category of coherent formal modules and derived global
sections of module sheaves. It also imports restriction in the derived category
of modules, for studying the cohomology of the stages over a common base ring.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] {X : Scheme.{u}} {J : X.IdealSheafData}

end AlgebraicGeometry.Scheme.CoherentFormalModules
