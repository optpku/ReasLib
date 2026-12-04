/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Derived tensor functors and quasi-coherent cohomology

This module re-exports the derived tensor functor associated to a complex on a ringed
site, which tensors differential graded modules over its endomorphism algebra with the
complex. It also exposes derived categories of modules on ringed spaces, the predicate
of quasi-coherence, and the full subcategory defined by a degreewise cohomology condition.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.CochainComplex.Enriched
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TensorWithObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}}
variable (K : CochainComplex X.toRingedSpace.Modules ℤ)

end AlgebraicGeometry.Scheme.DerivedQCoh
