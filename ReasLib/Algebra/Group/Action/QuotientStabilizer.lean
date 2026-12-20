/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Transitive actions as coset spaces

For a transitive action of `G` on `S` and a point `s : S`,
`quotientStabilizerEquivOfIsPretransitive` identifies `S` with the left cosets
of the stabilizer of `s`. The equivalence sends the coset represented by `g` to
`g • s` and is equivariant for the left action on the cosets. In particular,
the canonical map `MulAction.ofQuotientStabilizer G s` is bijective.
-/

@[expose] public section

universe u v

variable {G : Type u} {S : Type v} [Group G] [MulAction G S]

/-- The canonical equivalence from the quotient `G ⧸ G_s` to a transitive `G`-set `S`. -/
noncomputable def quotientStabilizerEquivOfIsPretransitive [MulAction.IsPretransitive G S] (s : S) :
    G ⧸ MulAction.stabilizer G s ≃ S :=
  (MulAction.orbitEquivQuotientStabilizer G s).symm.trans
    ((Set.equivOfEq (MulAction.orbit_eq_univ G s)).trans (Equiv.Set.univ S))

/-- The forward map of the quotient-stabilizer equivalence is the canonical map sending
the coset of `g` to `g • s`. -/
@[simp] theorem quotientStabilizerEquivOfIsPretransitive_apply
    [MulAction.IsPretransitive G S] (s : S) (x : G ⧸ MulAction.stabilizer G s) :
    quotientStabilizerEquivOfIsPretransitive s x = MulAction.ofQuotientStabilizer G s x := by
  refine Quotient.inductionOn' x fun g ↦ ?_
  rfl

/-- For a transitive action of `G` on `S`, the canonical equivariant map
`G ⧸ G_s → S`, sending `gG_s` to `g • s`, is bijective. Thus `S` is isomorphic to
the `G`-set `G ⧸ MulAction.stabilizer G s`. -/
theorem ofQuotientStabilizer_bijective_of_isPretransitive [MulAction.IsPretransitive G S] (s : S) :
    Function.Bijective (MulAction.ofQuotientStabilizer G s) := by
  have h : ⇑(quotientStabilizerEquivOfIsPretransitive s) = MulAction.ofQuotientStabilizer G s :=
    funext (quotientStabilizerEquivOfIsPretransitive_apply s)
  rw [← h]
  exact (quotientStabilizerEquivOfIsPretransitive s).bijective

/-- The quotient-stabilizer equivalence is `G`-equivariant. -/
theorem quotientStabilizerEquivOfIsPretransitive_equivariant
    [MulAction.IsPretransitive G S] (s : S) (g : G)
    (x : G ⧸ MulAction.stabilizer G s) :
    quotientStabilizerEquivOfIsPretransitive s (g • x) =
      g • quotientStabilizerEquivOfIsPretransitive s x := by
  simp [quotientStabilizerEquivOfIsPretransitive_apply, MulAction.ofQuotientStabilizer_smul]
