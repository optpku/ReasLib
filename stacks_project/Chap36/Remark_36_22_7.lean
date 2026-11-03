/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.InternalHom.Counit
public import stacks_project.Chap36.Lemma_36_22_6

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived RingedSite.Hom Scheme.Hom
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

/- Remark 36.22.7: for the affine Tor-independent base-change square of
Lemma 36.22.6, the internal-Hom base-change map commutes with multiplication and the map
induced by the counit `L(g')^* R(g')_* L ⟶ L`. -/

section Multiplication

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

variable (K' : RingedSpace.ModuleDerived (Spec B).toRingedSpace)

end Multiplication
