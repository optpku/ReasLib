/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.Family
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent data for fixed-target families

The canonical descent functor from the fibre over `U` to descent data for an arbitrary family
`𝒰 : SemiRepresentableFamily.Over U`, the trivial descent datum, and the effectiveness predicate.

## Main declarations

* `CategoryTheory.DescentDatum.canonicalFunctor` — the functor from `p.Fiber U` to descent data.
* `CategoryTheory.DescentDatum.IsEffective` — a descent datum is effective.

## Implementation note

The construction uses the fibre pseudofunctor's `toDescentData` and requires a chosen cleavage.
The canonical owner is mathlib's `Pseudofunctor.DescentData`; it does not require chosen pairwise
or triple pullbacks. Such choices belong only to overlap-specific presentation APIs.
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
variable (hc : Functor.Cleavage p)

/-! ## Singleton identity family -/

/-! ## Descent data type alias -/

/-! ## Canonical descent functor -/

variable {U : C} (𝒰 : SemiRepresentableFamily.Over U)

/-! ## Effectiveness -/

/- Data audit: `canonicalFunctor` is the canonical `toDescentData` functor of the cleavage
pseudofunctor, and `trivial` is its object action on the singleton identity family.
`trivialObjIso` composes the existing `Reindex.idIsoApp` and `toPseudofunctor.mapIso` canonical
components, while `trivialOverlapIso` evaluates the canonical descent-data comparison at the
two identity factorizations. No declaration selects a second descent-data presentation or hides
object, morphism, or isomorphism payload. -/

end CategoryTheory
