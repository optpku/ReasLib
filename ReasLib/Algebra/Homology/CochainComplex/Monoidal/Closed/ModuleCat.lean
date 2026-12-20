/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric

/-!
# Closed cochain complexes of modules

Integer cochain complexes of modules carry the canonical closed structure built from products of
degreewise module internal Homs. The resulting ambient internal Hom is canonically isomorphic to
the module-valued enriched Hom complex. This file owns the instance and that comparison; generic
closed-monoidal operations live in `ReasLib.CategoryTheory.Monoidal.Closed`.

@stack 0GWQ
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex ComplexShape

namespace CategoryTheory.CochainComplex.InternalHom

variable {R : Type u} [CommRing R]

/-- The canonical closed structure on integer cochain complexes of modules. -/
@[stacks 0GWQ "closed category of module cochain complexes", instance_reducible]
noncomputable instance moduleCat : MonoidalClosed (CochainComplex (ModuleCat R) ℤ) :=
  monoidalClosed

end CategoryTheory.CochainComplex.InternalHom
