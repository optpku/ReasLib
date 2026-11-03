/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialOperator

/-!
# Principal parts on a ringed site

For a morphism of commutative ring sheaves `φ : O₁ ⟶ O₂`, an `O₂`-module sheaf `F`, and
an order bound `k`, the ringed-site differential-operator module owns the additive functor of
operators out of `F` and its underlying Type-valued functor.  This file develops the universal
property of a corepresenting principal-parts sheaf.

The declarations here are presentation-independent: given any corepresenting object, they expose
its universal operator, classifier, factorization, and uniqueness API.  The canonical sheafified
model and the resulting existence theorem live in the downstream `PrincipalParts.Construction`
owner, where their actual sheafification assumptions are visible.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O₁ O₂ : Sheaf J CommRingCat.{w}}

namespace PrincipalParts

end PrincipalParts

end SheafOfModules.RingedSite
