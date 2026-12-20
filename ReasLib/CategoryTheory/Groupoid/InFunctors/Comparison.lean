/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.NatIso

/-!
# Comparison with groupoid-valued functors

Groupoid-valued functors have explicit presentations by object and arrow functors.
Morphisms of presentations correspond to natural transformations of their evaluations.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

namespace Hom

end Hom

namespace FromFunctor

variable (F : C ⥤ Grpd.{w, w})

set_option backward.privateInPublic true in
@[expose] private def arrowCarrier (T : C) : Type w :=
  Σ x : F.obj T, Σ y : F.obj T, (x ⟶ y)

set_option backward.privateInPublic true in
@[expose] private def arrowMap {T T' : C} (transition : T ⟶ T') :
    arrowCarrier F T → arrowCarrier F T' :=
  fun arrow ↦ ⟨(F.map transition).obj arrow.1, (F.map transition).obj arrow.2.1,
    (F.map transition).map arrow.2.2⟩

end FromFunctor

namespace FromFunctor

variable (F : C ⥤ Grpd.{w, w}) (T : C)

end FromFunctor

end CategoryTheory.GroupoidInFunctors
