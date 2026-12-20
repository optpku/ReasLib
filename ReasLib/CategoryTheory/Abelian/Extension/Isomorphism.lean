/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Isomorphism Classes of Fixed-Endpoint Extensions

The extension category supplies the relevant notion of isomorphism.  This
module therefore uses Mathlib's canonical `IsIsomorphic` setoid rather than a
parallel endpoint-isomorphism relation.
-/

namespace CategoryTheory

universe v u

open Limits

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {A B : C}

namespace Extension

/-- Presentation view of an isomorphism of fixed-endpoint extensions: an
isomorphism of middle objects satisfying the two endpoint equations.

The category-theoretic owner is `IsIsomorphic S T`; this view is retained for
constructing and eliminating extension isomorphisms componentwise. -/
def Isomorphic (S T : Extension A B) : Prop :=
  ∃ e : S.E ≅ T.E, S.f ≫ e.hom = T.f ∧ e.hom ≫ T.g = S.g

end Extension

/-- Definition 12.6.2: the isomorphism classes of extensions of `B` by `A`.

The canonical derived-category owner of the resulting degree-one extension
group is `Abelian.Ext B A 1`. -/
@[stacks 010K]
abbrev ExtensionClass (A B : C) :=
  _root_.Quotient (isIsomorphicSetoid (Extension A B))

namespace ExtensionClass

end ExtensionClass

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : C}

namespace Extension

end Extension

namespace ExtensionClass

end ExtensionClass

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : C} {S T : Extension A B}
variable (f : S ⟶ T)

end

end CategoryTheory
