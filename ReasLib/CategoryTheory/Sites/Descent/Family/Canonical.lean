/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.Presentation
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Transport
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical overlap formula for family descent data

The canonical descent datum is owned by `Pseudofunctor.DescentData`.  This file records the
chosen-overlap presentation of its comparison isomorphism as a single reusable bridge theorem.
The presentation-specific names stay in `SemiRepresentableFamily.Over`; the descent datum itself
is the canonical `DescentDatum` owner.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor Limits
open SemiRepresentableFamily.Over

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]
variable {p : S ⥤ C}
variable (hc : Functor.Cleavage p)
variable {U : C} {𝒰 : SemiRepresentableFamily.Over U}

namespace DescentDatum.Canonical

section CanonicalChoice

variable [𝒰.toPresieve.HasPairwisePullbacks]

end CanonicalChoice

end DescentDatum.Canonical

end CategoryTheory
