module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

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
