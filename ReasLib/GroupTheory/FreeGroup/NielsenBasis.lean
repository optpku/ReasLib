/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Group.FreeGroup.ClosureBasis
public import ReasLib.GroupTheory.FreeGroup.NielsenBounds

import all ReasLib.Algebra.Group.FreeGroup.Basis
import all ReasLib.GroupTheory.FreeGroup.Nielsen
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Free bases from Nielsen-reduced subsets

A Nielsen-reduced subset containing no inverse pairs is a free basis of
the subgroup it generates. A signed canonical generator lies in that
subgroup exactly when it belongs to the symmetrization of the subset.
Consequently, a Nielsen-reduced free basis for the entire free group
has the same symmetrization as the canonical basis.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

public section

universe u

open FreeGroup
open scoped Pointwise Symmetrization

namespace FreeGroup

variable {X : Type u} [DecidableEq X]

/-- A Nielsen-reduced subset containing no inverse pairs freely generates its closure. -/
theorem closure_preimage_isFreeGroupBasis_of_isNReduced
    (U : Set (FreeGroup X))
    (hU : IsNReduced U)
    (hinv : ∀ u ∈ U, u⁻¹ ∉ U) :
    IsFreeGroupBasis {x : Subgroup.closure U | (x : FreeGroup X) ∈ U} := by
  rw [closure_preimage_isFreeGroupBasis_iff_no_trivial_reduced_word]
  intro w hw hred
  let eval (a : U × Bool) : FreeGroup X := cond a.2 a.1.val a.1.val⁻¹
  have hmem (a : U × Bool) : eval a ∈ U^{±1} := by
    rcases a with ⟨a, _ | _⟩ <;> simp [eval, Set.symmetrization, a.property]
  have hchain : (w.map eval).IsChain (fun a b ↦ a * b ≠ 1) := by
    rw [List.isChain_map]
    apply hred.imp
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h hab <;> simp only [eval, Bool.cond_false, Bool.cond_true] at hab
    · have he : a.val⁻¹ = b.val := by simpa using (eq_inv_of_mul_eq_one_left hab)
      exact hinv a.val a.property (he ▸ b.property)
    · have he : a = b := Subtype.ext (inv_mul_eq_one.mp hab)
      exact Bool.noConfusion (h he)
    · have he : a = b := Subtype.ext (mul_inv_eq_one.mp hab)
      exact Bool.noConfusion (h he)
    · have he : a.val⁻¹ = b.val := by simpa using congrArg Inv.inv (eq_inv_of_mul_eq_one_left hab)
      exact hinv a.val a.property (he ▸ b.property)
  have hlen := hU.norm_list_prod_ge_length (w.map eval)
    (fun a ha ↦ by obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact hmem b) hchain
  intro heq
  rw [FreeGroup.lift_mk] at heq
  change (w.map eval).prod = 1 at heq
  rw [heq, norm_one, List.length_map] at hlen
  exact hw (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen))

private theorem exists_noncancelling_sublist {G : Type*} [Group G] (l : List G) :
    ∃ w : List G, w.Sublist l ∧ w.prod = l.prod ∧ w.IsChain (fun a b ↦ a * b ≠ 1) := by
  induction l with
  | nil => exact ⟨[], .slnil, rfl, .nil⟩
  | cons x xs ih =>
    obtain ⟨w, hsub, hp, hc⟩ := ih
    cases w with
    | nil => exact ⟨[x], hsub.cons_cons x, by simp [← hp], .singleton _⟩
    | cons y ys =>
      by_cases h : x * y = 1
      · exact ⟨ys, (List.tail_sublist _ |>.trans hsub).cons x,
          by simp [← hp, ← mul_assoc, h], hc.tail⟩
      · exact ⟨x :: y :: ys, hsub.cons_cons x, by simp [← hp], List.isChain_cons_cons.mpr ⟨h, hc⟩⟩

/-- For an N-reduced subset `U` of a free group, the canonical basis generators
and inverse generators lying in `Subgroup.closure U` are exactly those in
`U^{±1}`. The key argument writes an element of the closure as a reduced
product of letters from `U^{±1}` and applies the Nielsen length estimate. -/
theorem generator_symmetrization_inter_closure_eq
    (U : Set (FreeGroup X)) (hU : IsNReduced U) :
    ((Set.range (FreeGroupBasis.ofFreeGroup X))^{±1} ∩
        (Subgroup.closure U : Set (FreeGroup X))) =
      ((Set.range (FreeGroupBasis.ofFreeGroup X))^{±1} ∩ U^{±1}) := by
  ext x
  constructor
  · rintro ⟨hx, hxU⟩
    refine ⟨hx, ?_⟩
    have hn : x.norm = 1 := by
      change _ ∨ _ at hx
      rcases hx with ⟨i, rfl⟩ | hx
      · simp [norm_of]
      · obtain ⟨i, hi⟩ := (show x⁻¹ ∈ Set.range (FreeGroupBasis.ofFreeGroup X) from hx)
        rw [← norm_inv_eq (x := x), ← hi, FreeGroupBasis.ofFreeGroup_apply, norm_of]
    change x ∈ Subgroup.closure U at hxU
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hxU
    obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hxU
    obtain ⟨w, hsub, hw, hchain⟩ := exists_noncancelling_sublist l
    have hmem := fun y (hy : y ∈ w) ↦ hl y (hsub.subset hy)
    have hlen := hU.norm_list_prod_ge_length w hmem hchain
    rw [hw, hprod, hn] at hlen
    cases w with
    | nil => simp [← hprod, ← hw, norm_one] at hn
    | cons y ys =>
      have : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst ys
      rw [← hprod, ← hw, List.prod_singleton]
      exact hmem y (by simp)
  · rintro ⟨hx, hy⟩
    change _ ∨ _ at hy
    rcases hy with hy | hy
    · exact ⟨hx, Subgroup.subset_closure hy⟩
    · exact ⟨hx, (Subgroup.closure U).inv_mem_iff.mp (Subgroup.subset_closure hy)⟩

/-- If an N-reduced subset `U` is a free basis of the ambient free group, then
its symmetrization equals that of the canonical basis. This follows by applying
the closure intersection result together with the canonical and closure free
basis characterizations. -/
theorem generator_symmetrization_eq_of_isFreeGroupBasis
    (U : Set (FreeGroup X)) (hU : IsNReduced U) (hBasis : IsFreeGroupBasis U) :
    (Set.range (FreeGroupBasis.ofFreeGroup X))^{±1} = U^{±1} := by
  classical
  let S := (Set.range (FreeGroupBasis.ofFreeGroup X))^{±1}
  obtain ⟨f, hf, -⟩ := hBasis (fun u : U ↦ (⟨u.val, Subgroup.subset_closure u.property⟩ : Subgroup.closure U))
  obtain ⟨_, _, uniq⟩ := hBasis (Subtype.val : U → FreeGroup X)
  have hid : (Subgroup.closure U).subtype.comp f = MonoidHom.id _ :=
    (uniq _ (fun u ↦ congrArg Subtype.val (hf u))).trans (uniq _ (fun _ ↦ rfl)).symm
  have hclosure (x : FreeGroup X) : x ∈ Subgroup.closure U := by
    have hval := DFunLike.congr_fun hid x
    exact (show (f x).val = x from hval) ▸ (f x).property
  have hsub : S ⊆ U^{±1} := fun x hx ↦
    (show x ∈ S ∩ U^{±1} from generator_symmetrization_inter_closure_eq U hU ▸
      (show x ∈ S ∩ (Subgroup.closure U : Set _) from ⟨hx, hclosure x⟩)).2
  have hinv {x : FreeGroup X} (hx : x ∈ S) : x⁻¹ ∈ S := by
    change _ ∨ _ at hx ⊢
    simpa [Set.mem_inv] using hx.symm
  have hUS {u : FreeGroup X} (hu : u ∈ U) : u ∈ S := by
    by_contra h
    obtain ⟨g, hg, -⟩ := hBasis (fun y : U ↦ if y.val ∈ S then y.val else 1)
    have hfix (x : FreeGroup X) (hx : x ∈ S) (hxU : x ∈ U) : g x = x := by
      simpa [hx] using hg ⟨x, hxU⟩
    have gid : g = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      have hi : of i ∈ S := Or.inl ⟨i, FreeGroupBasis.ofFreeGroup_apply i⟩
      rcases (show of i ∈ U ∨ (of i)⁻¹ ∈ U from hsub hi) with hpos | hneg
      · exact hfix _ hi hpos
      · simpa using congrArg Inv.inv (hfix _ (hinv hi) hneg)
    exact hU.term_ne_one hu (by simpa [gid, h] using hg ⟨u, hu⟩)
  apply Set.Subset.antisymm hsub
  intro x hx
  rcases (show x ∈ U ∨ x⁻¹ ∈ U from hx) with hx | hx
  · exact hUS hx
  · simpa using hinv (hUS hx)

end FreeGroup
