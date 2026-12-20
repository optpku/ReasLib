/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Square
public import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Tactic.CrossRefAttribute

/-!
# The fibre-product right adjoint for module categories

Given a commuting square of commutative rings, extension of scalars defines a functor into the
categorical pullback of two module categories.  This file constructs its right adjoint explicitly:
on an object `(N, M', φ)` it is the kernel of the difference between the two canonical maps out of
`N × M'`.

@stack 0D2F
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Limits.CategoricalPullback

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Pullback

variable {R R' B B' : Type u}
variable [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
variable {s : B →+* R} {t : R' →+* R}

/-- The pullback category of modules used by the change-of-rings square. -/
@[stacks 0D2F "module-category pullback"]
abbrev Category (s : B →+* R) (t : R' →+* R) :=
  CategoricalPullback (ModuleCat.extendScalars.{u, u, u} s)
    (ModuleCat.extendScalars.{u, u, u} t)

/-- The product module containing the fibre-product right adjoint as a kernel. -/
@[stacks 0D2F "ambient product for the pullback right adjoint"]
abbrev sourceObj (f : B' →+* B) (g : B' →+* R') (X : Category s t) : ModuleCat.{u} B' :=
  Limits.prod ((ModuleCat.restrictScalars f).obj X.fst)
    ((ModuleCat.restrictScalars g).obj X.snd)

/-- The common target of the two comparison maps defining the fibre-product module. -/
@[stacks 0D2F "common target of the pullback comparison maps"]
abbrev targetObj (g : B' →+* R') (X : Category s t) : ModuleCat.{u} B' :=
  (ModuleCat.restrictScalars (t.comp g)).obj ((ModuleCat.extendScalars t).obj X.snd)

/-- Restriction of scalars along equal composite ring maps, represented by the identity transport. -/
@[stacks 0D2F "restriction transport across a commuting ring square"]
def restrictScalarsCommHom (f : B' →+* B) (g : B' →+* R')
    (hcomm : s.comp f = t.comp g) (M : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars (s.comp f)).obj M ⟶
      (ModuleCat.restrictScalars (t.comp g)).obj M :=
  (eqToIso (congrArg (fun h ↦ (ModuleCat.restrictScalars h).obj M) hcomm)).hom

/-- The comparison from the restricted first component to the common base-changed target. -/
@[stacks 0D2F "left comparison map for the pullback module"]
abbrev leftMap (f : B' →+* B) (g : B' →+* R') (hcomm : s.comp f = t.comp g)
    (X : Category s t) :
    (ModuleCat.restrictScalars f).obj X.fst ⟶ targetObj g X :=
  (ModuleCat.restrictScalars f).map ((ModuleCat.extendRestrictScalarsAdj s).unit.app X.fst) ≫
    (ModuleCat.restrictScalarsComp f s).inv.app ((ModuleCat.extendScalars s).obj X.fst) ≫
    (ModuleCat.restrictScalars (s.comp f)).map X.iso.hom ≫
    restrictScalarsCommHom f g hcomm ((ModuleCat.extendScalars t).obj X.snd)

/-- The comparison from the restricted second component to the common base-changed target. -/
@[stacks 0D2F "right comparison map for the pullback module"]
abbrev rightMap (g : B' →+* R') (X : Category s t) :
    (ModuleCat.restrictScalars g).obj X.snd ⟶ targetObj g X :=
  (ModuleCat.restrictScalars g).map ((ModuleCat.extendRestrictScalarsAdj t).unit.app X.snd) ≫
    (ModuleCat.restrictScalarsComp g t).inv.app ((ModuleCat.extendScalars t).obj X.snd)

/-- The left comparison map from the ambient product module. -/
@[stacks 0D2F "left map from the ambient product module"]
abbrev productLeftMap (f : B' →+* B) (g : B' →+* R')
    (hcomm : s.comp f = t.comp g) (X : Category s t) : sourceObj f g X ⟶ targetObj g X :=
  Limits.prod.fst ≫ leftMap f g hcomm X

/-- The right comparison map from the ambient product module. -/
@[stacks 0D2F "right map from the ambient product module"]
abbrev productRightMap (f : B' →+* B) (g : B' →+* R')
    (X : Category s t) : sourceObj f g X ⟶ targetObj g X :=
  Limits.prod.snd ≫ rightMap g X

/-- The difference map whose kernel is the fibre-product module. -/
@[stacks 0D2F "difference map defining the pullback module"]
abbrev difference (f : B' →+* B) (g : B' →+* R') (hcomm : s.comp f = t.comp g)
    (X : Category s t) : sourceObj f g X ⟶ targetObj g X :=
  productLeftMap f g hcomm X - productRightMap f g X

end CategoryTheory.ModuleCat.Pullback
