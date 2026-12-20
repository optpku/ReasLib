/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

/-!
# Sites defined by indexed covering families

`PreZeroHypercover.IsSite` gives axioms for a collection of indexed families of
arrows with a common target. Each isomorphism gives a singleton covering family,
and replacing each member of a covering family by a covering family of its domain
gives a cover by the composite arrows. Pulling back a covering family along any
arrow into its target gives a covering family with the same index type. The last
axiom supplies the individual pullbacks and their projections.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Category Limits

variable {C : Type u} [Category.{v} C]

namespace PreZeroHypercover

/-- A selected collection of indexed families is a site when it contains isomorphisms,
is closed under indexed refinement, and admits covering pullback families. -/
class IsSite (coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)) : Prop where
  has_isos : ∀ {S T : C} (f : S ⟶ T) [IsIso f],
    ∃ (indexType : Type w) (_ : Unique indexType),
      ({ I₀ := indexType, X := fun _ => S, f := fun _ => f } : PreZeroHypercover T) ∈
        coverings T
  locality : ∀ {target : C} (family : PreZeroHypercover.{w} target),
    family ∈ coverings target →
      ∀ (refinements : ∀ index, PreZeroHypercover.{w} (family.X index)),
        (∀ index, refinements index ∈ coverings (family.X index)) →
          family.bind refinements ∈ coverings target
  base_change : ∀ {target target' : C} (family : PreZeroHypercover.{w} target),
    family ∈ coverings target → (base : target' ⟶ target) →
      ∃ (pullbackObj : family.I₀ → C)
        (first : ∀ index, pullbackObj index ⟶ target')
        (second : ∀ index, pullbackObj index ⟶ family.X index),
        (∀ index, IsPullback (first index) (second index) base (family.f index)) ∧
          ({ I₀ := family.I₀, X := pullbackObj, f := first } :
            PreZeroHypercover target') ∈ coverings target'

end PreZeroHypercover

end CategoryTheory
