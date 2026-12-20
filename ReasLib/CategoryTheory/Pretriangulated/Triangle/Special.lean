/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Special and Co-special Triangles

This leaf separates the Hom-exactness properties of an arbitrary triangle from
the stronger hypothesis that it is distinguished.  The covariant property is
primitive; the contravariant property is its canonical opposite-category view.
This makes both properties available in settings where a chosen class of
triangles is not yet installed as a pretriangulated structure.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe v u

namespace CategoryTheory.Pretriangulated.Triangle

open CategoryTheory.Pretriangulated.Opposite

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]

/-- Remark 13.4.4 (1), Stacks 09WA: a triangle is special when every shift has
exact covariant Hom sequences in all three adjacent positions. -/
@[stacks 09WA]
class IsSpecial (T : Triangle D) : Prop where
  /-- Exactness at the second object of each shifted special triangle. -/
  exact₂ (n : ℤ) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₁))
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₂))
  /-- Exactness at the third object of each shifted special triangle. -/
  exact₃ (n : ℤ) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₂))
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₃))
  /-- Exactness at the shifted first object of each shifted special triangle. -/
  exact₁ (n : ℤ) (W : D) :
    Function.Exact
      ((preadditiveCoyoneda.obj (op W)).map ((T⟦n⟧ : Triangle D).mor₃))
      ((preadditiveCoyoneda.obj (op W)).map (((T⟦n⟧ : Triangle D).mor₁)⟦(1 : ℤ)⟧'))

namespace IsSpecial

variable {T : Triangle D}

end IsSpecial

/-- Remark 13.4.4 (2), Stacks 09WA: a triangle is co-special when its canonical
opposite-category triangle is special. This is the natural contravariant
Hom-exactness view. -/
@[stacks 09WA]
noncomputable abbrev IsCoSpecial (T : Triangle D) : Prop :=
  IsSpecial ((triangleOpEquivalence D).functor.obj (op T))

namespace IsCoSpecial

variable {T : Triangle D}

end IsCoSpecial

section Distinguished

variable [HasZeroObject D] [Pretriangulated D]

end Distinguished

end CategoryTheory.Pretriangulated.Triangle
