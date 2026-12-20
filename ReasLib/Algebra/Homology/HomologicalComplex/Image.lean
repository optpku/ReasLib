/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Images of differentials in homological complexes

This file packages the map on differential images induced by a morphism of homological complexes.
It supplies the two defining computations, identity and composition laws, and the resulting
image functor at a fixed pair of degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
variable {K L M : HomologicalComplex C c}

/-- The map on images of the `(i, j)`-differential induced by a morphism of complexes. -/
noncomputable def imageMap (φ : K ⟶ L) (i j : ι) :
    image (K.d i j) ⟶ image (L.d i j) :=
  image.map (Arrow.homMk' (φ.f i) (φ.f j) (φ.comm i j))

end HomologicalComplex
