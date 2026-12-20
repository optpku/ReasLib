/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Truncated simplicial objects concentrated in one degree

This leaf owns the objectwise and morphism-level construction of `Truncated.concentrated B k`,
together with its top object.  Functoriality and universal Hom descriptions are separate layers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

namespace concentrated.raw

variable [HasZeroObject A]

/-- The object assignment of the `k`-truncated simplicial object concentrated in degree `k`.
It is `B` in top degree and the zero object in every lower degree. -/
@[stacks 018Y "concentrated object assignment"]
def obj (B : A) (k : ℕ) : (SimplexCategory.Truncated k)ᵒᵖ → A :=
  fun X ↦ if X.unop.1.len = k then B else ⊥_ A

/-- Transport a morphism between top-degree truncated simplices to an endomorphism of the
standard top simplex. -/
@[stacks 018Y "concentrated top endomorphism"]
def topEndomorphism {k : ℕ} {X Y : (SimplexCategory.Truncated k)ᵒᵖ}
    (f : X ⟶ Y) (hX : X.unop.1.len = k) (hY : Y.unop.1.len = k) : ⦋k⦌ ⟶ ⦋k⦌ :=
  eqToHom (SimplexCategory.ext hY).symm ≫ f.unop.hom ≫ eqToHom (SimplexCategory.ext hX)

/-- The morphism assignment of the concentrated truncated simplicial object. The identity
endomorphism in top degree acts by the transported identity of `B`; every other morphism acts
by zero. -/
@[stacks 018Y "concentrated morphism assignment"]
def map (B : A) (k : ℕ) {X Y : (SimplexCategory.Truncated k)ᵒᵖ}
    (f : X ⟶ Y) : obj B k X ⟶ obj B k Y :=
  if hX : X.unop.1.len = k then
    if hY : Y.unop.1.len = k then
      if topEndomorphism f hX hY = 𝟙 ⦋k⦌ then
        eqToHom (ite_eq_left hX) ≫ eqToHom (ite_eq_left hY).symm
      else 0
    else 0
  else 0

end concentrated.raw

section Construction

variable [HasZeroObject A]

end Construction

namespace concentrated

/-- The top object of the `k`-truncated simplex category. -/
@[stacks 018Y "top object of the truncated simplex category"]
abbrev top (k : ℕ) : SimplexCategory.Truncated k := ⦋k, le_rfl⦌ₖ

end concentrated

end CategoryTheory.SimplicialObject.Truncated
