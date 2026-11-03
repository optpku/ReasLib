/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.CohenMacaulay

/-!
# The object property of Cohen–Macaulay families of curves

`𝒞urves^{CM}` is the full subcategory of families of curves whose
structure morphism is Cohen–Macaulay. These checks retain the predicate and
scheme-over-field API for source files importing this module.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

#check (AlgebraicGeometry.AlgebraicSpace.Spaces.Curves.schemeOverFieldHom :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k),
    ofOver (Over.mk X.hom) ⟶
      ofOver (Over.mk (𝟙 (Spec (CommRingCat.of k)))))

#check (AlgebraicGeometry.AlgebraicSpace.Spaces.Curves.schemeOverFieldHom_eq :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k),
    schemeOverFieldHom X = ofOverHomMk X.hom (Category.comp_id X.hom))

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
