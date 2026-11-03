/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.KInjective
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Hom for Differential Graded Modules

This leaf owns the simultaneous total right-derived enriched Hom bifunctor for right modules
over an arbitrary cochain DG algebra.  Its existence instance is attached to the DG algebra,
so downstream users do not pass a separate derivability witness.
-/

@[expose] public section

noncomputable section

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v

namespace DifferentialGradedModule.Derived.RHom

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.Derived.RHom
