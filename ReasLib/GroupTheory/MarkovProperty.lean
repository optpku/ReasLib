/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Markov properties of finitely presented groups

A Markov property is an isomorphism-invariant property of finitely
presented groups with two witnesses. Some finitely presented group has
the property, and some finitely presented group embeds in no finitely
presented group with the property. The class `Group.IsMarkovProperty`
packages these conditions and gives an equivalence for transporting the
property across group isomorphisms.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 4.
-/

public section

universe u

set_option autoImplicit false

namespace Group

/-- A property `P` of finitely presented groups is a Markov property when it is
invariant under isomorphism of finitely presented groups, some finitely presented group has `P`,
and some finitely presented group embeds in no finitely presented group having `P`. -/
class IsMarkovProperty (P : (G : Type u) → [Group G] → Prop) : Prop where
  /-- The property is preserved along multiplicative equivalences out of a finitely presented
  group. -/
  of_mulEquiv {G H : Type u} [Group G] [Group H]
      (e : G ≃* H) (_ : IsFinitelyPresented G) :
      P G → P H
  /-- Some finitely presented group satisfies the property. -/
  exists_with_property :
    ∃ (G₁ : Type u) (_ : Group G₁) (_ : IsFinitelyPresented G₁), P G₁
  /-- Some finitely presented group cannot embed in any finitely presented group satisfying the
  property. -/
  exists_embedding_obstruction :
    ∃ (G₂ : Type u) (_ : Group G₂) (_ : IsFinitelyPresented G₂),
      ∀ {H : Type u} [Group H] (_ : IsFinitelyPresented H) (_ : P H) (f : G₂ →* H),
        ¬ Function.Injective f

namespace IsMarkovProperty

variable {P : (G : Type u) → [Group G] → Prop} [IsMarkovProperty P]

/-- A Markov property is invariant under multiplicative equivalence between finitely presented
groups. -/
theorem iff_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (hG : IsFinitelyPresented G) :
    P G ↔ P H := by
  constructor
  · exact IsMarkovProperty.of_mulEquiv e hG
  · exact IsMarkovProperty.of_mulEquiv e.symm
      (Group.IsFinitelyPresented.equiv e (h := hG))

end IsMarkovProperty

end Group
