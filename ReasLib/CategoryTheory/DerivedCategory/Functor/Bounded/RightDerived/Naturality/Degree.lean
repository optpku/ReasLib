/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Naturality
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of canonical bounded-below right-derived degrees

This file specializes model-independent degree functoriality to canonical bounded-below total
right-derived functors.  It also records compatibility with the degree-zero comparison from the
underived functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

namespace degree

/-- A natural transformation of additive functors induces a transformation between each
canonical right-derived degree. -/
@[stacks 015A "naturality of canonical bounded-below right-derived degrees"]
noncomputable abbrev map
    {F G : A ⥤ B} [F.Additive] [G.Additive]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    [G.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (τ : F ⟶ G) (i : ℤ) :
    Bounded.degree F i ⟶ Bounded.degree G i :=
  RightDerived.degree.map (Bounded.map τ) i

end degree

end CategoryTheory.Functor.RightDerived.Bounded
