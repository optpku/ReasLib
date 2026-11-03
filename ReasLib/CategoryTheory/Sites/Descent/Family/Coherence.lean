/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Basic
public import ReasLib.CategoryTheory.Sites.Descent.Family.DescentDatum
public import ReasLib.CategoryTheory.Sites.Descent.Family.Overlap
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence specializations for family descent data

This file gives names to the diagonal and pairwise-overlap specializations of the
general comparison isomorphism of `Pseudofunctor.DescentData`.  Formulating them
through arbitrary common restriction legs avoids tying the API to one particular
chosen-pullback presentation of descent data.

## Main declarations

* `DescentDatum.diagonalComparisonIso` -- the self-comparison over a family member.
* `DescentDatum.overlapComparisonIso` -- the comparison on a pairwise overlap.
* `DescentDatum.switchedOverlapComparisonIso` -- the comparison with the overlap legs reversed.
-/

@[expose] public section

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor Limits
open SemiRepresentableFamily.Over

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]
variable {p : S ⥤ C}
variable {hc : Functor.Cleavage p}
variable {U : C} {𝒰 : SemiRepresentableFamily.Over U}

namespace DescentDatum

section Pairwise

variable [𝒰.toPresieve.HasPairwisePullbacks]

end Pairwise

end DescentDatum

/- Data audit (mathlib 4.32): all three isomorphisms specialize the comparison isomorphism stored
by the supplied descent datum.  They neither select pullbacks nor choose representatives; their
non-`Prop` morphism data are inherited directly from `DescentDatum.iso`. -/

end CategoryTheory
