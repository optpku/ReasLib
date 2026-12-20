/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import ReasLib.GroupTheory.Nielsen

import all ReasLib.GroupTheory.Nielsen
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Find

/-!
# Nielsen reduction in free groups

The Nielsen conditions on a symmetrized set of free-group elements
exclude the identity and bound cancellation in products of two
and three terms. The pair condition says that a nonidentity
product is at least as long as either factor. The triple condition
requires the middle term to retain some letters when neither
adjacent pair multiplies to the identity.

For any finite list, Nielsen moves can remove identity entries and
enforce the pair condition. The proof minimizes total reduced word
length and then the number of entries among reachable lists.
-/

public section

universe u

open scoped Pointwise

namespace Set

/-- The symmetrization `U^{±1}` of a set of elements of a group. -/
def symmetrization {α : Type*} [Group α] (U : Set α) : Set α :=
  U ∪ U⁻¹

end Set

namespace Symmetrization

scoped notation:max U "^{±1}" => Set.symmetrization U

end Symmetrization

open scoped Symmetrization

namespace FreeGroup

variable {X : Type u} [DecidableEq X]

/-- A subset of a free group is `N`-reduced when the Nielsen conditions `(N0)` through `(N2)` hold
for all elements of `U^{±1}`. -/
class IsNReduced (U : Set (FreeGroup X)) : Prop where
  /-- Condition `(N0)`: every element of `U^{±1}` is nontrivial. -/
  n0 {u : FreeGroup X} (hu : u ∈ U^{±1}) : u ≠ 1
  /-- Condition `(N1)`: whenever `uv ≠ 1`, the reduced length of `uv` is at least the reduced
  length of each factor. -/
  n1 {u v : FreeGroup X} (hu : u ∈ U^{±1}) (hv : v ∈ U^{±1}) (huv : u * v ≠ 1) :
      max (norm u) (norm v) ≤ norm (u * v)
  /-- Condition `(N2)`: if neither adjacent product is trivial, then the reduced length of the
  triple product is strictly larger than `|u| - |v| + |w|`. -/
  n2 {u v w : FreeGroup X}
      (hu : u ∈ U^{±1})
      (hv : v ∈ U^{±1})
      (hw : w ∈ U^{±1})
      (huv : u * v ≠ 1)
      (hvw : v * w ≠ 1) :
      (norm u : ℤ) - norm v + norm w < norm (u * v * w)

/-- The empty subset of a free group is `N`-reduced. -/
theorem isNReduced_empty : IsNReduced (∅ : Set (FreeGroup X)) where
  n0 := by
    intro u hu
    rcases hu with hu | hu <;> cases hu
  n1 := by
    intro u v hu hv huv
    rcases hu with hu | hu <;> cases hu
  n2 := by
    intro u v w hu hv hw huv hvw
    rcases hu with hu | hu <;> cases hu

namespace IsNReduced

variable {U : Set (FreeGroup X)}

/-- Every element of an `N`-reduced subset is nontrivial. -/
theorem term_ne_one (hU : IsNReduced U) {u : FreeGroup X} (hu : u ∈ U) :
    u ≠ 1 :=
  hU.n0 (Or.inl hu)

end IsNReduced

private def totalNorm (L : List (FreeGroup X)) : ℕ := (L.map norm).sum

private theorem sum_le_of_sublist {a b : List ℕ} (h : a.Sublist b) : a.sum ≤ b.sum := by
  induction h with
  | slnil => rfl
  | cons x _ ih => simpa using ih.trans (Nat.le_add_left _ x)
  | cons_cons x _ ih => simpa using Nat.add_le_add_left ih x

private theorem shorter_set {L : List (FreeGroup X)} (i : Fin L.length)
    {g : FreeGroup X} (hg : norm g < norm (L.get i)) :
    totalNorm (L.set i g) < totalNorm L := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons x L ih =>
    cases i using Fin.cases with
    | zero => simpa [totalNorm] using Nat.add_lt_add_right hg (totalNorm L)
    | succ i =>
      have h := ih i hg
      simpa [totalNorm] using Nat.add_lt_add_left h (norm x)

/-- Squaring a nonidentity element strictly increases its reduced word length. -/
theorem norm_lt_norm_square {g : FreeGroup X} (hg : g ≠ 1) : norm g < norm (g * g) := by
  have hdec := reduceCyclically.conj_conjugator_reduceCyclically g.toWord
  have hnonempty : reduceCyclically g.toWord ≠ [] := by
    intro h
    have he := congrArg FreeGroup.mk hdec
    rw [h, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel, mk_toWord] at he
    exact hg he.symm
  have hpos := List.length_pos_of_ne_nil hnonempty
  have hlen := congrArg List.length hdec
  rw [← pow_two]
  unfold norm
  rw [toWord_pow, reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord]
  simp only [List.length_append, invRev_length, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul] at hlen ⊢
  omega

private theorem norm_le_norm_square (g : FreeGroup X) : norm g ≤ norm (g * g) := by
  by_cases hg : g = 1
  · simp [hg]
  · exact (norm_lt_norm_square hg).le

omit [DecidableEq X] in
private theorem signed_entry {L : List (FreeGroup X)} {g : FreeGroup X}
    (hg : g ∈ (Set.range L.get)^{±1}) :
    ∃ i : Fin L.length, L.get i = g ∨ L.get i = g⁻¹ := by
  rcases hg with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨i, Or.inl hi⟩
  · exact ⟨i, Or.inr hi⟩

omit [DecidableEq X] in
/-- Multiply two signed entries using Nielsen moves, changing only the first entry. -/
theorem nielsen_transforms_to_set_signed_mul {V : List (FreeGroup X)}
    {i j : Fin V.length} (hij : i ≠ j) {a b : FreeGroup X}
    (hi : V.get i = a ∨ V.get i = a⁻¹) (hj : V.get j = b ∨ V.get j = b⁻¹) :
    nielsen_transforms_to V (V.set i (a * b)) := by
  let W := V.set i a
  have hW : nielsen_transforms_to V W := by
    rcases hi with hi | hi
    · have he : W = V := by simp [W, ← hi]
      rw [he]
    · exact .single (Or.inl ⟨i, i.isLt, by change W = V.set i (V.get i)⁻¹; rw [hi, inv_inv]⟩)
  let Z := W.set j b
  have hZ : nielsen_transforms_to W Z := by
    have hj' : W[j.val]'(by simp [W, j.isLt]) = V.get j := by
      apply List.getElem_set_of_ne
      exact fun h ↦ hij (Fin.ext h)
    rcases hj with hj | hj
    · have he : Z = W := by
        dsimp [Z]
        rw [← hj, ← hj']
        simp
      rw [he]
    · exact .single (Or.inl ⟨j, by simp [W, j.isLt], by change Z = W.set j (W[j.val]'(by simp [W, j.isLt]))⁻¹; rw [hj', hj, inv_inv]⟩)
  have hn : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  let Y := (V.set i (a * b)).set j b
  have hY : nielsen_transforms_to Z Y := by
    apply Relation.ReflTransGen.single
    right; left
    refine ⟨i, j, by simp [Z, W, i.isLt], by simp [Z, W, j.isLt],
      fun h ↦ hij (Fin.ext h), ?_⟩
    have hzi : Z.get ⟨i, by simp [Z, W, i.isLt]⟩ = a := by
      change (W.set j b)[i.val]'(by simp [W, i.isLt]) = a
      rw [List.getElem_set_of_ne hn.symm]
      simp [W]
    have hzj : Z.get ⟨j, by simp [Z, W, j.isLt]⟩ = b := by
      change (W.set j b)[j.val]'(by simp [W, j.isLt]) = b
      simp [W]
    rw [hzi, hzj]
    dsimp [Y, Z, W]
    rw [← List.set_comm (a * b) b hn, ← List.set_comm b (a * b) hn.symm, List.set_set]
    exact List.set_comm b (a * b) hn.symm
  have hget : (V.set i (a * b))[j.val]'(by simp [j.isLt]) = V.get j :=
    List.getElem_set_of_ne hn (a * b) (by simp [j.isLt])
  have hrestore : nielsen_transforms_to Y (V.set i (a * b)) := by
    have hback : (V.set i (a * b)).set j (V.get j) = V.set i (a * b) := by
      rw [← hget]
      exact List.set_getElem_self _
    rcases hj with hj | hj
    · have he : Y = V.set i (a * b) := by
        dsimp [Y]
        exact congrArg (fun g ↦ (V.set i (a * b)).set j g) hj.symm |>.trans hback
      rw [he]
    · apply Relation.ReflTransGen.single
      left
      refine ⟨j, by simp [Y, j.isLt], ?_⟩
      have hy : Y.get ⟨j, by simp [Y, j.isLt]⟩ = b := by
        change ((V.set i (a * b)).set j b)[j.val]'(by simp [j.isLt]) = b
        simp
      rw [hy, ← hj]
      dsimp [Y]
      rw [List.set_set]
      exact hback.symm
  exact hW.trans (hZ.trans (hY.trans hrestore))

private theorem n0_n1_of_minimal (V : List (FreeGroup X))
    (minimal : ∀ W, nielsen_transforms_to V W →
      totalNorm W ≤ totalNorm V → W.length ≤ V.length →
      (totalNorm W < totalNorm V ∨ W.length < V.length) → False) :
    (∀ g ∈ (Set.range V.get)^{±1}, g ≠ 1) ∧
      ∀ g h, g ∈ (Set.range V.get)^{±1} → h ∈ (Set.range V.get)^{±1} →
        g * h ≠ 1 → max (norm g) (norm h) ≤ norm (g * h) := by
  constructor
  · intro g hg he
    subst g
    obtain ⟨i, hi | hi⟩ := signed_entry hg
    all_goals
      have hz : V.get i = 1 := by simpa using hi
      apply minimal (V.eraseIdx i) (.single (Or.inr (Or.inr ⟨i, i.isLt, hz, rfl⟩)))
      · have hs := List.eraseIdx_sublist (l := V) i.val
        exact sum_le_of_sublist (hs.map norm)
      · exact (List.eraseIdx_sublist (l := V) i.val).length_le
      · right
        rw [List.length_eraseIdx, ite_eq_left i.isLt]
        have := i.isLt
        omega
  · intro g h hg hh hgh
    have bound (a b : FreeGroup X) (ha : a ∈ (Set.range V.get)^{±1})
        (hb : b ∈ (Set.range V.get)^{±1}) (hab : a * b ≠ 1) :
        norm a ≤ norm (a * b) := by
      by_contra! hlt
      obtain ⟨i, hi⟩ := signed_entry ha
      obtain ⟨j, hj⟩ := signed_entry hb
      have hij : i ≠ j := by
        rintro rfl
        rcases hi with hi | hi <;> rcases hj with hj | hj
        · have he : a = b := hi.symm.trans hj
          exact (not_lt_of_ge (norm_le_norm_square a)) (by simpa [← he] using hlt)
        · exact hab (by rw [hi.symm.trans hj]; exact inv_mul_cancel _)
        · exact hab (by rw [hj.symm.trans hi]; exact mul_inv_cancel _)
        · have he : a = b := inv_injective (hi.symm.trans hj)
          exact (not_lt_of_ge (norm_le_norm_square a)) (by simpa [← he] using hlt)
      have hprod := nielsen_transforms_to_set_signed_mul hij hi hj
      have hiNorm : norm (V.get i) = norm a := by rcases hi with hi | hi <;> rw [hi]; simp
      have hshort := shorter_set i (g := a * b) (hiNorm ▸ hlt)
      exact minimal _ hprod hshort.le (by simp) (Or.inl hshort)
    apply max_le (bound g h hg hh hgh)
    have hinv (a : FreeGroup X) (ha : a ∈ (Set.range V.get)^{±1}) :
        a⁻¹ ∈ (Set.range V.get)^{±1} := by
      change _ ∨ _ at ha ⊢
      simpa only [Set.mem_inv, inv_inv] using ha.symm
    have hhg : h⁻¹ * g⁻¹ ≠ 1 := by
      intro he
      exact hgh (by simpa only [mul_inv_rev, inv_inv, inv_one] using congrArg Inv.inv he)
    simpa only [← mul_inv_rev, norm_inv_eq] using bound _ _ (hinv h hh) (hinv g hg) hhg

/-- Nielsen moves can eliminate identity entries and enforce the Nielsen pair inequality. -/
theorem exists_nielsen_transform_satisfying_n0_n1 (U : List (FreeGroup X)) :
    ∃ V, nielsen_transforms_to U V ∧
      (∀ g ∈ (Set.range V.get)^{±1}, g ≠ 1) ∧
      ∀ g h, g ∈ (Set.range V.get)^{±1} → h ∈ (Set.range V.get)^{±1} →
        g * h ≠ 1 → max (norm g) (norm h) ≤ norm (g * h) := by
  classical
  let P (a : ℕ) := ∃ V, nielsen_transforms_to U V ∧
    totalNorm V * (U.length + 1) + V.length = a
  have hex : ∃ a, P a := ⟨_, U, .refl, rfl⟩
  obtain ⟨V, hv, hmin⟩ := Nat.find_spec hex
  have minimal (W : List (FreeGroup X)) (hw : nielsen_transforms_to V W)
      (hn : totalNorm W ≤ totalNorm V) (hl : W.length ≤ V.length)
      (hlt : totalNorm W < totalNorm V ∨ W.length < V.length) : False := by
    have h := Nat.find_min' hex (show P _ from ⟨W, hv.trans hw, rfl⟩)
    rw [← hmin] at h
    rcases hlt with hlt | hlt
    · exact (not_lt_of_ge h) (Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos _)) hl)
    · exact (not_lt_of_ge h) (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hn) hlt)
  exact ⟨V, hv, n0_n1_of_minimal V minimal⟩

end FreeGroup
