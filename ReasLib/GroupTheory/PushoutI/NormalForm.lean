/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.GroupTheory.PushoutI.TwoFactor
public import ReasLib.GroupTheory.PushoutI.SyllableLength

/-!
# Normal forms in a two-factor amalgamated free product

A normal form of a nonidentity element is a reduced alternating word
representing it. For any choice of transversal, the word length is the
maximum of one and the transversal syllable length. The lower bound of
one accounts for nonidentity elements of the amalgamated subgroup, which
have transversal syllable length zero but are represented by singleton
words. In particular, all normal forms of an element have the same length.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 5.
-/

@[expose] public section

open Monoid.CoprodI Monoid.PushoutI Monoid.PushoutI.NormalWord

universe u v

set_option autoImplicit false

namespace Subgroup.amalgamatedProductAlong

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {A : Subgroup G} {B : Subgroup H} (e : A ≃* B)

/-- A normal form of a nonidentity element `w` in the free product amalgamated along `e`
is a reduced alternating word `u` whose product is `w`. A syllable in the amalgamated
subgroup is allowed when the word is a singleton. -/
def IsNormalForm (w : amalgamatedProductAlong e) (u : Word (twoFactorFamily G H)) : Prop :=
  w ≠ 1 ∧ Reduced e u ∧ ofWord e u = w

private theorem maps_injective :
    ∀ b, Function.Injective (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom) b)
  | false => by
      intro a₁ a₂ h
      exact Subtype.ext <| congrArg ULift.down h
  | true => by
      intro a₁ a₂ h
      exact e.injective <| Subtype.ext <| congrArg ULift.down h

/-- For any transversal `d`, a normal form of `w` has length `max 1 (syllableLength d w)`.
A nonidentity element of the amalgamated subgroup has transversal syllable length zero and
is represented by a single syllable. -/
theorem length_eq_max_one_syllableLength
    (d : Transversal (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)))
    {w : amalgamatedProductAlong e} {u : Word (twoFactorFamily G H)}
    (hu : IsNormalForm e w u) :
    u.toList.length = max 1 (syllableLength d w) := by
  classical
  obtain ⟨hw, hred, hprod⟩ := hu
  have hpos : 0 < u.toList.length := by
    by_contra! h
    have hnil : u.toList = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    apply hw
    rw [← hprod]
    simp only [ofWord, Word.prod, hnil, List.map_nil, List.prod_nil]
    exact map_one (Monoid.PushoutI.ofCoprodI (φ :=
      twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)))
  by_cases hstrict : Monoid.PushoutI.Reduced
      (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)) u
  · obtain ⟨normal, hnormal, hindices⟩ := hstrict.exists_normalWord_prod_eq d
    have hlength : normal.toList.length = u.toList.length := by
      simpa only [List.length_map] using congrArg List.length hindices
    let normalize : amalgamatedProductAlong e ≃ NormalWord d :=
      @NormalWord.equiv _ _ _ _ _ _ d (Classical.decEq Bool)
        (fun b ↦ Classical.decEq (twoFactorFamily G H b))
    have hnormalized : (normalize w).prod = w := normalize.symm_apply_apply w
    have heq : normal = normalize w :=
      NormalWord.prod_injective (hnormal.trans (hprod.trans hnormalized.symm))
    have hsyllable : syllableLength d w = u.toList.length := by
      change (normalize w).toList.length = u.toList.length
      exact heq ▸ hlength
    rw [hsyllable, max_eq_right (Nat.succ_le_of_lt hpos)]
  · have hshort : u.toList.length ≤ 1 := hred.resolve_right hstrict
    have hlen : u.toList.length = 1 := by omega
    obtain ⟨letter, hlist⟩ := List.length_eq_one_iff.mp hlen
    have hletter : letter.2 ∈
        (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom) letter.1).range := by
      by_contra h
      apply hstrict
      intro g hg
      have hg' : g = letter := List.mem_singleton.mp (hlist ▸ hg)
      subst g
      exact h
    obtain ⟨a, ha⟩ := hletter
    have hbase : w ∈
        (Monoid.PushoutI.base (twoFactorAmalgamatingMaps
          A.subtype (B.subtype.comp e.toMonoidHom))).range := by
      refine ⟨a, ?_⟩
      rw [← hprod, ofWord, Word.prod, hlist, List.map_singleton, List.prod_singleton,
        ofCoprodI_of, ← ha, of_apply_eq_base]
    rw [hlen, (syllableLength_eq_zero_iff_mem_base_range d w).mpr hbase, max_eq_left (by decide)]

/-- Any two normal forms of the same nonidentity element in the amalgamated product
have the same syllable length. -/
theorem length_eq_of_isNormalForm
    {w : amalgamatedProductAlong e} {u v : Word (twoFactorFamily G H)}
    (hu : IsNormalForm e w u)
    (hv : IsNormalForm e w v) :
    u.toList.length = v.toList.length := by
  obtain ⟨d⟩ := transversal_nonempty
    (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)) (maps_injective e)
  rw [length_eq_max_one_syllableLength e d hu, length_eq_max_one_syllableLength e d hv]

end Subgroup.amalgamatedProductAlong
