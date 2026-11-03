/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.CompositionHomotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded

/-!
# Restriction of Scalars for Differential Graded Modules

This leaf packages restriction of scalars along a homomorphism of cochain
differential graded algebras.  It exposes the construction at the module,
ordinary-category, differential-graded-category, closed-category, and
homotopy-category levels. Derived restriction is owned by the separate `Restriction.Derived`
leaf, so this foundational construction does not depend on derived-functor machinery.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MorphismProperty
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

noncomputable section

universe u v w x y

namespace CochainDGAlgebra.Hom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R} {E : CochainDGAlgebra.{u, w} R}
  {F : CochainDGAlgebra.{u, x} R}

end CochainDGAlgebra.Hom
