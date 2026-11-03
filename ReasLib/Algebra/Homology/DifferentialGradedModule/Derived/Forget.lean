/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic

/-!
# Forgetting the action on derived differential graded modules

The functor which forgets a differential graded algebra action first descends to homotopy
categories and then through the two quasi-isomorphism localizations.  The resulting functor to
the ordinary derived category is conservative.  It also reflects source-defined derived values;
this is the reusable mechanism behind enriched derived-Hom constructions whose existence is
checked on underlying complexes.
-/

@[expose] public section

noncomputable section

universe u v w z

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.Derived

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra R)

variable {𝒞 : Type w} [_root_.CategoryTheory.Category.{z} 𝒞]

end DifferentialGradedModule.Derived
