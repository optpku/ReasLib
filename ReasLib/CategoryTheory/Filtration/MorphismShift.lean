/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import ReasLib.CategoryTheory.Filtration.Category

/-!
# Morphisms Which Shift a Filtration

This file defines filtered morphisms of filtration degree `r`: an ambient morphism has this
property when it carries stage `p` into stage `p+r`.  Such a morphism has canonical maps on the
shifted stages and on the corresponding graded pieces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject.Hom

variable {X Y Z : DecreasingFilteredObject C}

/-- A filtered morphism raises the filtration by `r` when it maps stage `p` into stage `p+r` for
every integer `p`. -/
@[stacks 012N "morphism raising a filtration"]
def RaisesFiltrationBy (f : X ⟶ Y) (r : ℤ) : Prop :=
  ∀ p : ℤ,
    (Y.filtration.stage (p + r)).Factors
      ((X.filtration.stage p).arrow ≫ f.hom)

namespace RaisesFiltrationBy

variable {f : X ⟶ Y} {r : ℤ}

/-- The map from stage `p` of the source to stage `p+r` of the target. -/
@[stacks 012N "shifted filtration-stage map"]
noncomputable def stageMap (hf : f.RaisesFiltrationBy r) (p : ℤ) :
    X.stage p ⟶ Y.stage (p + r) :=
  (Y.filtration.stage (p + r)).factorThru
    ((X.filtration.stage p).arrow ≫ f.hom) (hf p)

section GradedPiece

variable [HasZeroMorphisms C] [HasCokernels C]

end GradedPiece

end RaisesFiltrationBy

end DecreasingFilteredObject.Hom

end CategoryTheory
