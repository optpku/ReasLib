/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.DerivedMap
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Hom
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Resolution
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.KInjective
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Hom

/-!
# A property-(P)/K-injective model of the tensor-Hom comparison

This file owns the explicit computation used for the derived Hom comparison associated to a
complex `K` on a ringed site. Property-(P) modules compute the left-derived tensor functor, while
a K-injective resolution computes global derived Hom. The resulting cochain map is concrete and
does not depend on a global choice of resolutions.

The model is kept separate from the abstract source and target bifunctors.  The named source and
target model isomorphisms identify its concrete comparison with the descended transformation on
arbitrary derived DG modules.  This must not be confused with right-deriving
`Hom(F(-), F(-))` in both variables.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace SheafOfModules.RingedSite.TensorWithObject.Derived.Hom.Model

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

open DifferentialGradedCategory.HomComplex

end SheafOfModules.RingedSite.TensorWithObject.Derived.Hom.Model
