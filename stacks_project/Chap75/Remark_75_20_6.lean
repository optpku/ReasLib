/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.InternalHom.GlobalCounit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.InternalHom.Counit

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.Hom
open CategoryTheory.Limits CategoryTheory.MonoidalClosed
open CategoryTheory.DerivedCategory CategoryTheory.Functor

universe u

/- Remark 75.20.6: for the affine Tor-independent base-change square of
Lemma 75.20.5, scalar-valued global derived Hom base change commutes with multiplication and the map
induced by the counit `L(g')^* R(g')_* L ⟶ L`. -/

section Multiplication

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)
variable (K' : DerivedCategory (ModuleCat.{u} B))

end Multiplication
