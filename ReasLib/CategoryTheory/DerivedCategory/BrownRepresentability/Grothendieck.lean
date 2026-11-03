/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Brown Representability for Grothendieck Derived Categories

The unbounded derived category of a Grothendieck abelian category need not be compactly
generated.  Its Brown-representability theorem is instead exposed through a detecting
factorization set, which is the abstraction consumed by the general Brown API.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe w v u v' u'

namespace CategoryTheory.DerivedCategory.Brown

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A] [IsGrothendieckAbelian.{max (max u v) w} A]

end CategoryTheory.DerivedCategory.Brown

namespace CategoryTheory.Functor.Brown.Grothendieck

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A] [IsGrothendieckAbelian.{max (max u v) w} A]
variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [_root_.CategoryTheory.IsTriangulated D]

end CategoryTheory.Functor.Brown.Grothendieck
