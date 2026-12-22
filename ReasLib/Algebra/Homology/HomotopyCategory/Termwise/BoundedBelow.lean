/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Naturality.Plus
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Termwise Bounded-Below Homotopy Categories

This leaf is independent of a choice of injective, projective, flat, or other
termwise property. It turns an `ObjectProperty` on an abelian category into
the corresponding full subcategory of its bounded-below homotopy category and
provides the quotient bridge from bounded-below cochain complexes.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace HomotopyCategory.Plus

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]

/-- The bounded-below homotopy objects whose representing cochain complexes
have all terms in `P`. -/
@[stacks 013W]
def termsIn (P : ObjectProperty 𝒜) : ObjectProperty (HomotopyCategory.Plus 𝒜) :=
  fun K ↦ ∀ n : ℤ, P (K.obj.as.X n)

/-- The full subcategory of bounded-below homotopy objects whose terms lie in
the object property `P`. -/
@[stacks 013W]
abbrev TermsIn (P : ObjectProperty 𝒜) :=
  (termsIn 𝒜 P).FullSubcategory

namespace TermsIn

variable {P : ObjectProperty 𝒜}

/-- The canonical inclusion of a termwise-defined bounded-below homotopy
subcategory into the bounded-below homotopy category. -/
abbrev ι : TermsIn 𝒜 P ⥤ HomotopyCategory.Plus 𝒜 :=
  (termsIn 𝒜 P).ι

/-- The canonical inclusion of a termwise-defined bounded-below homotopy
subcategory is fully faithful. -/
abbrev fullyFaithfulι : (ι 𝒜 (P := P)).FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

end TermsIn

end HomotopyCategory.Plus

end CategoryTheory

namespace CochainComplex

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]

namespace Plus.TermsIn

end Plus.TermsIn

end CochainComplex

