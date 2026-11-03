/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.DescentDatum
public import ReasLib.CategoryTheory.Sites.Descent.Family.Overlap.Choice
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
import Mathlib.Tactic.CrossRefAttribute

/-!
# Chosen-overlap presentations of family descent data

`DescentDatum` is the canonical, representation-independent owner.  When a consumer needs the
literal chosen pairwise/triple pullback presentation used by the Stacks text, `DescentDatum.Chosen`
packages mathlib's `DescentData'`. The comparison is mathlib's canonical equivalence; the two
conversion functors below are only its projections.
-/

@[expose] public section

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open SemiRepresentableFamily.Over

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]
variable {p : S ⥤ C}

namespace DescentDatum

end DescentDatum

end CategoryTheory
