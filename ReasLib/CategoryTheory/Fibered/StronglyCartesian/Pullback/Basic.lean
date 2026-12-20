/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Chosen
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback squares from strongly cartesian morphisms

This file owns the general square criterion and the canonical first projection of the lifted
pullback square.  The cone and stability consequences are layered separately.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open IsStronglyCartesian IsHomLift IsPreFibered

variable {C : Type u₁} [Category.{v₁} C]
variable {E : Type u₂} [Category.{v₂} E]

variable (p : E ⥤ C) {x y z w : E} (φ : x ⟶ y) (ψ : z ⟶ y)

namespace IsStronglyCartesian

namespace Pullback

/-- The first projection of the canonical total-category pullback candidate.  The apex and
second projection are mathlib's chosen `IsPreFibered.pullbackObj` and
`IsPreFibered.pullbackMap`; this definition names only the genuinely new arrow obtained from the
strongly cartesian universal property of `φ`. -/
@[stacks 06N5 "canonical pullback first projection"]
noncomputable def fst
    [p.IsPreFibered] [HasPullback (p.map φ) (p.map ψ)]
    [p.IsStronglyCartesian (p.map φ) φ] :
    IsPreFibered.pullbackObj (p := p) rfl
        (pullback.snd (p.map φ) (p.map ψ)) ⟶ x :=
  IsStronglyCartesian.map p (p.map φ) φ
    (IsPullback.of_hasPullback (p.map φ) (p.map ψ)).w.symm
    (IsPreFibered.pullbackMap (p := p) rfl
      (pullback.snd (p.map φ) (p.map ψ)) ≫ ψ)

end Pullback
end IsStronglyCartesian
end CategoryTheory.Functor
