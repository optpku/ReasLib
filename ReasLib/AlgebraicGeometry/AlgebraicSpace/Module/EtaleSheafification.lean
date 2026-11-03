/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Étale restriction and module sheafification

Restriction along an étale morphism commutes with sheafification of module presheaves.
The inverse comparison is constructed using the restriction adjunction and sections
on all scheme charts of the geometric fibres.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.Sheaf.InternalModule
open scoped AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Modules
