/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Truncation
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Object
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Index
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Truncated
public import ReasLib.CategoryTheory.Functor.IndexedCoproduct.ConstHom
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant-source Hom equivalences for simplicial copowers

@stack 018V

This file is the simplicial specialization of the category-generic
`Functor.indexedCoprod.constHom.homEquiv`.  Full and genuinely truncated copowers are direct
specializations.  The restriction of a full copower differs only by the presentation
isomorphism `copower.truncation.iso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace copower.constHom

section Full

variable {U : SSet.{v}} {X : C} {V : SimplicialObject C}

end Full

section FullUlift

variable {U : SSet.{w}} {X : C} {V : SimplicialObject C}

end FullUlift

end copower.constHom

namespace copower.truncation.constHom

section Restricted

variable {n : ℕ} {U : SSet.{v}} {X : C} {V : SimplicialObject C}

end Restricted

section RestrictedUlift

variable {n : ℕ} {U : SSet.{w}} {X : C} {V : SimplicialObject C}

end RestrictedUlift

end copower.truncation.constHom

namespace Truncated.copower.constHom

section Truncated

variable {n : ℕ} {U : SSet.Truncated.{v} n} {X : C}
variable {V : SimplicialObject.Truncated C n}

end Truncated

section TruncatedUlift

variable {n : ℕ} {U : SSet.Truncated.{w} n} {X : C}
variable {V : SimplicialObject.Truncated C n}

end TruncatedUlift

end Truncated.copower.constHom

end CategoryTheory.SimplicialObject
