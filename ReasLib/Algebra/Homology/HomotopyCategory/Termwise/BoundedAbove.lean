/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Map
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Naturality.Plus
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Termwise Bounded-Above Homotopy Categories

This leaf turns an object property on an abelian category into the corresponding full
subcategory of its bounded-above homotopy category.  It is the formal dual of the bounded-below
termwise owner and provides the quotient bridge from bounded-above cochain complexes.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace HomotopyCategory.Minus

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The bounded-above homotopy objects whose representing cochain complexes have all terms in
`P`. -/
def termsIn (P : ObjectProperty A) : ObjectProperty (HomotopyCategory.Minus A) :=
  fun K ↦ ∀ n : ℤ, P (K.obj.as.X n)

/-- The full subcategory of bounded-above homotopy objects whose terms lie in `P`. -/
abbrev TermsIn (P : ObjectProperty A) :=
  (termsIn A P).FullSubcategory

namespace TermsIn

variable {P : ObjectProperty A}

/-- The canonical inclusion of a termwise-defined bounded-above homotopy subcategory. -/
abbrev ι : TermsIn A P ⥤ HomotopyCategory.Minus A :=
  (termsIn A P).ι

/-- The termwise bounded-above inclusion is fully faithful. -/
abbrev fullyFaithfulι : (ι A (P := P)).FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

end TermsIn

end HomotopyCategory.Minus

end CategoryTheory

namespace CochainComplex

variable (A : Type u) [Category.{v} A] [Abelian A]

namespace Minus.TermsIn

end Minus.TermsIn

end CochainComplex

