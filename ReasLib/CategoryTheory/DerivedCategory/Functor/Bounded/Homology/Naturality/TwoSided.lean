/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor.Naturality.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.TwoSided
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.TwoSided.Naturality

/-!
# Naturality of bounded homology comparisons

The comparison between ordinary homology of a termwise mapped bounded complex and homology
in the bounded derived category is natural in the additive functor. Named source and target
transformations hide the required whiskering from downstream users.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy.Bounded.Homology

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
  {F G : A ⥤ B} [F.Additive] [G.Additive]

namespace homologyFunctorIso

end homologyFunctorIso

end CategoryTheory.Functor.Homotopy.Bounded.Homology
