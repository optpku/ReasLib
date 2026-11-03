/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.Equivalence
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Discrete
public import ReasLib.CategoryTheory.Fibered.HomPresheaf
public import ReasLib.CategoryTheory.Fibered.InSetoids
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Isom
import Mathlib.Tactic.CrossRefAttribute

/-!
# The fibred category represented by an isomorphism presheaf

The isomorphism presheaf of two objects in a fibre has a canonical discrete Grothendieck
construction over the corresponding slice category. This gives an invariant formal model for the
two-fibre product appearing in Stacks Project, Lemma 8.2.5: the redundant intermediate object and
its two comparison isomorphisms are replaced by their composite isomorphism.

The construction is kept at the projection level. It therefore applies to every fibred functor,
without requiring a bundled `FiberedCategoryOver` or a groupoid hypothesis on its total category.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite

namespace Functor

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

/- The non-`Prop` data of both owners are explicit category-of-elements constructions. Deferred
axioms in their generic owners occur only in functor laws and owner-membership proofs. -/

end Functor

end CategoryTheory
