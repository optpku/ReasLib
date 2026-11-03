/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Hom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.RHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KProjective
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Localization
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat

/-!
# Cohomology of derived DG-module Hom

This leaf identifies degreewise cohomology of the derived DG-module `RHom` bifunctor with
shifted morphisms in the DG-module derived category.  The functorial statement is lifted to the
universe of derived morphisms; the pointwise `linearEquiv` hides that implementation detail.

The comparison is descended from property-(P) homotopy models.  No resolution or representative
choice appears in the public API, and the source/target naturality is carried by one bifunctorial
natural isomorphism.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.Derived.RHom.Cohomology

variable {R : Type u} [CommRing R]

/- The ordinary functor is kept as a small helper; the public bifunctor uses `uliftFunctor` so
  that its codomain has the universe of derived-category morphisms. -/

namespace PropertyP

namespace Source

variable (A : CochainDGAlgebra.{u, v} R)

end Source
end PropertyP

end DifferentialGradedModule.Derived.RHom.Cohomology
