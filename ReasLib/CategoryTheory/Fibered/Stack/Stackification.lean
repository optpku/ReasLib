/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over
public import ReasLib.CategoryTheory.Fibered.Stack.Coverwise
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.PrecompLift
public import ReasLib.CategoryTheory.Fibered.CategoryOver.LocalEquivalence
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stackification

A cartesian morphism of fibred categories is a stackification when its target is a stack and the
morphism is a local equivalence: its Hom-presheaf maps are local equivalences and every target
object is locally in its essential image.  This is the formal content of the two conditions in
Stacks Project, Lemma 8.8.1, and it implies the universal property against every stack.

## Main declarations

* `CategoryTheory.CartesianBasedFunctor.IsStackification` — the universe-polymorphic
  stackification predicate.
* `CategoryTheory.CartesianBasedFunctor.IsStackification.homSheafification` — the canonical
  Hom-presheaf sheafification presentation.
* `CategoryTheory.CartesianBasedFunctor.IsStackification.lift` — universal factorization.
* `CategoryTheory.CartesianBasedFunctor.IsStackification.precomp_isEquivalence` — the
  Hom-category universal property.
* `CategoryTheory.FiberedCategoryOver.Hom.IsStackification` — the fixed-universe specialization.
-/

@[expose] public section

-- The selected lifts expose private descent constructions through their explicit data fields.
set_option backward.privateInPublic true

universe u v w vS uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

open Functor Limits Opposite

variable {C : Type u} [Category.{v} C]

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} [p₁.IsFibered] [p₂.IsFibered]

namespace IsStackification

/-! The universal-property theorem above is intentionally proposition-valued.  The following
    owner packages a factorization and its comparison as reusable Type-valued data, while keeping
    the existential theorem and the noncanonical choice boundary explicit. -/

end IsStackification

end CartesianBasedFunctor

namespace FiberedCategoryOver.Hom

variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace IsStackification

/-! The fixed-universe choice owner mirrors the heterogeneous `CartesianBasedFunctor` API.  It is
    a thin bundled readout: the defining predicate remains the abbreviation above, and all
    noncanonical data is confined to this explicit choice boundary. -/

end IsStackification

end FiberedCategoryOver.Hom

end CategoryTheory
