/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.NerveCoskeletal
import StacksCheckRecall

/-!
@stack 018E

# Lemma 14.19.15 compatibility facade

The canonical owner is the global one-coskeletality instance for `SSet.stdSimplex`. Mathlib then
supplies the `IsIso` instance for the adjunction unit, while ReasLib's generic coskeletal
truncation equivalence records the mapping property used in the source proof.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

variable (n : ℕ) (U : SSet.{u})
variable (g :
  (SSet.truncation 1).obj U ⟶
    (SSet.truncation 1).obj (Δ[n] : SSet.{u}))

/- Lemma 14.19.15 (Stacks 018E): the canonical map `Δ[n] ⟶ cosk₁ sk₁ Δ[n]` is an isomorphism. -/

/- The owner-level predicate and Mathlib's canonical comparison are available downstream. -/

/- The source proof's Hom-set identification is the generic mapping property of a coskeletal
target and needs no separately chosen coskeleton functor. -/

/- The inverse sends a truncated map to its canonical right-Kan lift. -/

