/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.PushoutI
public import ReasLib.GroupTheory.Coprod.TwoFactorFamily

/-!
# Two-factor amalgamated free products

This file constructs the free product of two groups with subgroups identified
along a specified isomorphism. It gives the embeddings of the factors, the
map from the amalgamated subgroup, and evaluation of alternating words.

Words of length at most one are reduced. In a longer reduced word, each
syllable lies outside the image of the amalgamating map in its factor.
For injective amalgamating maps, any nonempty reduced word represents a
nonidentity element.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory* (1977), Chapter 4.
-/

@[expose] public section

universe u v w

set_option autoImplicit false

open Monoid Monoid.CoprodI Monoid.PushoutI MulEquiv

namespace Monoid.PushoutI

section

variable {A : Type u} {G : Type v} {H : Type w}
variable [Group A] [Group G] [Group H]
variable (φG : A →* G) (φH : A →* H)

/-- An alternating word of nonidentity letters is reduced for the diagram given by
`φG` and `φH` if it has length at most one or each letter lies outside the image of
the amalgamating map in its factor. -/
abbrev TwoFactorReduced (w : Word (twoFactorFamily G H)) : Prop :=
  w.toList.length ≤ 1 ∨ Reduced (twoFactorAmalgamatingMaps φG φH) w

/-- For words of length greater than one, `TwoFactorReduced` is exactly the canonical condition
that no letter lies in the image of the base-group map. -/
theorem twoFactorReduced_iff_of_one_lt_length
    {w : Word (twoFactorFamily G H)}
    (hw : 1 < w.toList.length) :
    TwoFactorReduced φG φH w ↔ Reduced (twoFactorAmalgamatingMaps φG φH) w := by
  constructor
  · intro h
    rcases h with hlen | hred
    · omega
    · exact hred
  · intro h
    exact Or.inr h

private theorem twoFactorMaps_injective
    (hφG : Function.Injective φG) (hφH : Function.Injective φH) :
    ∀ b, Function.Injective (twoFactorAmalgamatingMaps φG φH b)
  | false => (ulift.symm : G ≃* twoFactorFamily G H false).injective.comp hφG
  | true => (ulift.symm : H ≃* twoFactorFamily G H true).injective.comp hφH

/-- A positive-length reduced word evaluates to a nonidentity element in the two-factor
amalgamated free product of injective maps `φG` and `φH`. This includes singleton words
whose nonidentity letter lies in the image of an amalgamating map. -/
theorem twoFactorReduced_prod_ne_one
    (hφG : Function.Injective φG) (hφH : Function.Injective φH)
    {word : Word (twoFactorFamily G H)}
    (hw : TwoFactorReduced φG φH word)
    (hn : 1 ≤ word.toList.length) :
    ofCoprodI word.prod ≠ (1 : PushoutI (twoFactorAmalgamatingMaps φG φH)) := by
  have hmaps := twoFactorMaps_injective φG φH hφG hφH
  intro heval
  by_cases hlen : word.toList.length = 1
  · obtain ⟨letter, hlist⟩ := List.length_eq_one_iff.mp hlen
    have hletter := word.ne_one letter (by rw [hlist]; exact List.mem_cons_self)
    rw [Word.prod, hlist, List.map_singleton, List.prod_singleton, ofCoprodI_of] at heval
    apply hletter
    exact of_injective hmaps letter.fst (heval.trans (map_one (of letter.fst)).symm)
  · have hred := (twoFactorReduced_iff_of_one_lt_length φG φH (by omega)).mp hw
    have hmem : ofCoprodI word.prod ∈ (base (twoFactorAmalgamatingMaps φG φH)).range :=
      ⟨1, by rw [map_one, heval]⟩
    have hempty := hred.eq_empty_of_mem_range hmaps hmem
    simp [hempty, Word.empty] at hn

end

end Monoid.PushoutI

namespace Subgroup

section

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {A : Subgroup G} {B : Subgroup H}

/-- The free product of `G` and `H` with the subgroups `A` and `B` amalgamated along `e`. -/
abbrev amalgamatedProductAlong (e : A ≃* B) : Type (max u v) :=
  PushoutI (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom))

namespace amalgamatedProductAlong

section

variable (e : A ≃* B)

/-- An alternating word of nonidentity letters in the amalgamated product along `e`
is reduced if it has length at most one or every letter lies outside the amalgamated
subgroup in its factor. Alternation and nonidentity are encoded in `Monoid.CoprodI.Word`. -/
abbrev Reduced (w : Word (twoFactorFamily G H)) : Prop :=
  TwoFactorReduced A.subtype (B.subtype.comp e.toMonoidHom) w

/-- For words of length greater than one, reducedness along `e` is equivalent to exclusion
of every letter from the image of the amalgamated subgroup in its factor. -/
theorem reduced_iff_of_one_lt_length
    {w : Word (twoFactorFamily G H)}
    (hw : 1 < w.toList.length) :
    Reduced e w ↔
      Monoid.PushoutI.Reduced
        (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)) w := by
  simpa [Subgroup.amalgamatedProductAlong.Reduced] using
    Monoid.PushoutI.twoFactorReduced_iff_of_one_lt_length
      A.subtype (B.subtype.comp e.toMonoidHom) hw

/-- The canonical left homomorphism of `G` into `Subgroup.amalgamatedProductAlong e`. -/
abbrev left : G →* Subgroup.amalgamatedProductAlong e :=
  (PushoutI.of false).comp (ulift.symm.toMonoidHom : G →* twoFactorFamily G H false)

/-- The canonical right homomorphism of `H` into `Subgroup.amalgamatedProductAlong e`. -/
abbrev right : H →* Subgroup.amalgamatedProductAlong e :=
  (PushoutI.of true).comp (ulift.symm.toMonoidHom : H →* twoFactorFamily G H true)

/-- The canonical left homomorphism into the free product amalgamated along `e` is injective. -/
theorem left_injective :
    Function.Injective (left e : G →* Subgroup.amalgamatedProductAlong e) := by
  have hmaps := twoFactorMaps_injective A.subtype (B.subtype.comp e.toMonoidHom)
    Subtype.coe_injective (Subtype.coe_injective.comp e.injective)
  exact (PushoutI.of_injective hmaps false).comp
    (ulift.symm : G ≃* twoFactorFamily G H false).injective

/-- The canonical right homomorphism into the free product amalgamated along `e` is injective. -/
theorem right_injective :
    Function.Injective (right e : H →* Subgroup.amalgamatedProductAlong e) := by
  have hmaps := twoFactorMaps_injective A.subtype (B.subtype.comp e.toMonoidHom)
    Subtype.coe_injective (Subtype.coe_injective.comp e.injective)
  exact (PushoutI.of_injective hmaps true).comp
    (ulift.symm : H ≃* twoFactorFamily G H true).injective

/-- The canonical homomorphism from the amalgamated subgroup `A` into
`Subgroup.amalgamatedProductAlong e`. -/
abbrev base : A →* Subgroup.amalgamatedProductAlong e :=
  PushoutI.base (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom))

/-- Evaluate an alternating word of nonidentity letters in the two-factor amalgamated product along `e`. -/
abbrev ofWord (w : Word (twoFactorFamily G H)) :
    Subgroup.amalgamatedProductAlong e :=
  ofCoprodI w.prod

end

end amalgamatedProductAlong

end

end Subgroup
