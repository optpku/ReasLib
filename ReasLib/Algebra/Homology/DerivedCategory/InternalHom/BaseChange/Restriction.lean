/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Bifunctor
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.InternalHom
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative RHom across extension and restriction of scalars

@stack 0E1W

This file specializes the internal-Hom comparison for a monoidal adjunction to
derived extension and restriction of scalars.  It keeps the tensor comparison
and the two coherent canonical-`RHom` presentations explicit.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.Restriction

variable {R S : Type u} [CommRing R] [CommRing S]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} R))]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} S))]

/-- The canonical derived restriction functor used by the relative `RHom` comparison. -/
@[stacks 0E1W "derived restriction functor for relative RHom"]
noncomputable abbrev restriction (σ : R →+* S) :=
  ModuleCat.derivedRestrictionOfScalars.{u} σ

end CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.Restriction
