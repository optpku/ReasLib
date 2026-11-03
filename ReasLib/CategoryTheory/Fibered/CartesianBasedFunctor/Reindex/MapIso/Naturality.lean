/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex.MapIso.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction

/-!
# Naturality of cartesian-functor reindexing comparisons

This module gives fiber, total-category, pseudofunctor-map, and conjugation forms of the
objectwise reindexing comparison.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

universe uS₁ vS₁ uS₂ vS₂

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

/- Proof strategy: forget to the total category and postcompose with the target cartesian arrow;
use the two factorization identities and functoriality to reduce both sides to the same map. -/

/- Proof strategy: apply `congrArg (fun k ↦ k.1)` to
`Reindex.mapIso.hom.naturality F χ₁ χ₂ f α`. -/

/- Proof strategy: transport `Reindex.mapIso.hom.naturality F χ₁ χ₂ f α` across
`toPseudofunctor.mapIso χ₁` and `toPseudofunctor.mapIso χ₂`; both bridges are `eqToIso`, so
equality elimination reduces the statement to the cleavage presentation. -/

/- Proof strategy: conjugate `Reindex.mapIso.hom.naturality F χ₁ χ₂ f α` by the inverse
components and cancel the two inverse laws. -/

/- Proof strategy: apply `congrArg (fun k ↦ k.1)` to
`Reindex.mapIso.inv.naturality F χ₁ χ₂ f α`. -/

/- Proof strategy: reverse `Reindex.mapIso.inv.naturality F χ₁ χ₂ f α`, then transport its
source and target reindexing functors across the two `toPseudofunctor.mapIso` bridges. -/

end CartesianBasedFunctor

end CategoryTheory
