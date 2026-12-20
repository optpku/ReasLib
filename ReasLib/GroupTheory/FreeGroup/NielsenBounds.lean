/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.GroupTheory.FreeGroup.NielsenSegments
import all ReasLib.GroupTheory.FreeGroup.NielsenSegments

/-!
# Length bounds for Nielsen-reduced products

Take a list of elements from a Nielsen-reduced set and its inverses,
with no adjacent inverse pair. The reduced word length of the
product is at least the number of factors and at least the reduced
word length of each individual factor. These bounds follow by
controlling cancellation at the boundaries between successive
factors.
-/

public section

universe u

open FreeGroup
open scoped Pointwise Symmetrization

namespace FreeGroup.IsNReduced

variable {X : Type u} [DecidableEq X]
variable {U : Set (FreeGroup X)}

private theorem lengthWithPrefix {U : Set (FreeGroup X)} (hU : IsNReduced U)
    (t : List (FreeGroup X)) (u : FreeGroup X)
    (hmem : ∀ v ∈ u :: t, v ∈ U^{±1})
    (hchain : (u :: t).IsChain (fun a b ↦ a * b ≠ 1))
    (p l r : List (X × Bool)) (hu : u.toWord = l ++ r)
    (hred : IsReduced (p ++ r)) (hl : l.length < u.norm)
    (htrim : ∀ (v : FreeGroup X), t.head? = some v → ∀ d : Boundary u v,
      l.length + d.common.length < u.norm) :
    p.length + (u :: t).length ≤
      (FreeGroup.mk p * (FreeGroup.mk l)⁻¹ * (u :: t).prod).norm ∧
    ∀ a ∈ u :: t, p.length + a.norm ≤
      (FreeGroup.mk p * (FreeGroup.mk l)⁻¹ * (u :: t).prod).norm + l.length := by
  induction t generalizing u p l r with
  | nil =>
    have he : (FreeGroup.mk p * (FreeGroup.mk l)⁻¹ * (u :: []).prod) =
        FreeGroup.mk (p ++ r) := by
      simp only [List.prod_singleton]
      conv_lhs => rw [← mk_toWord (x := u), hu]
      simp only [← mul_mk, mul_assoc, inv_mul_cancel_left]
    rw [he, norm, toWord_mk, hred.reduce_eq]
    have hlen := congrArg List.length hu
    simp only [List.length_append] at hlen ⊢
    unfold norm at hl
    constructor
    · simp only [List.length_cons, List.length_nil]
      omega
    · intro a ha
      have := List.mem_singleton.mp ha
      subst a
      unfold norm
      omega
  | cons v t ih =>
    obtain ⟨huv, htail⟩ := List.isChain_cons_cons.mp hchain
    have huU := hmem u (by simp)
    have hmemTail (a : FreeGroup X) (ha : a ∈ v :: t) := hmem a (List.mem_cons_of_mem _ ha)
    obtain ⟨d⟩ := boundaryExists u v
    have hsmall := htrim v rfl d
    have hlen := congrArg List.length d.hu
    simp only [List.length_append, invRev_length] at hlen
    have hll : l.length ≤ d.left.length := by
      unfold norm at hsmall
      omega
    let middle := d.left.drop l.length
    have hs : d.left = l ++ middle := by
      have ht := congrArg (List.take l.length) (hu.symm.trans d.hu)
      simp only [List.take_append_of_le_length, le_refl, List.take_length] at ht
      rw [List.take_append_of_le_length hll] at ht
      simpa only [← ht, middle] using (List.take_append_drop l.length d.left).symm
    have hm : middle ≠ [] := by
      intro hh
      have hlen' := congrArg List.length hs
      simp only [hh, List.append_nil] at hlen'
      unfold norm at hsmall
      omega
    have hr : r = middle ++ invRev d.common := by
      apply List.append_cancel_left (as := l)
      simpa only [hs, List.append_assoc] using hu.symm.trans d.hu
    have hpm : IsReduced (p ++ middle) :=
      hred.infix ⟨[], invRev d.common, by simp only [hr, List.nil_append, List.append_assoc]⟩
    have hmr : IsReduced (middle ++ d.right) :=
      d.red.infix ⟨l, [], by simp only [hs, List.append_nil, List.append_assoc]⟩
    have hpnext := IsReduced.append_overlap hpm hmr hm
    have hdl := boundaryLen hU huU (hmemTail v (by simp)) huv d
    have hvnorm : 0 < v.norm := Nat.pos_of_ne_zero
      (fun hz ↦ hU.n0 (hmemTail v (by simp)) (norm_eq_zero.mp hz))
    have hnext := ih v hmemTail htail (p ++ middle) d.common d.right d.hv hpnext
      (by have := hdl.2; omega) (by
        intro z hz e
        cases t with
        | nil => simp at hz
        | cons t ts =>
          simp only [List.head?_cons, Option.some.injEq] at hz
          subst z
          exact noTripleOverlap hU huU (hmemTail v (by simp)) (hmemTail t (by simp))
            huv (List.isChain_cons_cons.mp htail).1 d e)
    have he :
        FreeGroup.mk p * (FreeGroup.mk l)⁻¹ * (u :: v :: t).prod =
        FreeGroup.mk (p ++ middle) * (FreeGroup.mk d.common)⁻¹ * (v :: t).prod := by
      simp only [List.prod_cons]
      have hword : u = FreeGroup.mk (l ++ middle ++ invRev d.common) := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := u), hu, hr]
        rw [List.append_assoc]
      conv_lhs => rw [hword]
      simp only [← mul_mk, ← inv_mk, mul_assoc, inv_mul_cancel_left]
    rw [he]
    have hmpos := List.length_pos_of_ne_nil hm
    refine ⟨?_, ?_⟩
    · have hcount := hnext.1
      simp only [List.length_append, List.length_cons] at hcount ⊢
      omega
    · intro a ha
      have hsplit := congrArg List.length hs
      have hleft := hdl.1
      have hright := hdl.2
      unfold norm at hleft
      simp only [List.length_append] at hsplit
      rcases List.mem_cons.mp ha with rfl | ha
      · have hb := hnext.2 v (by simp)
        simp only [List.length_append] at hb
        change _ + a.toWord.length ≤ _
        omega
      · have hb := hnext.2 a ha
        simp only [List.length_append] at hb
        omega

private theorem productLengthBounds
    (hU : IsNReduced U) (w : List (FreeGroup X))
    (hwU : ∀ u ∈ w, u ∈ U^{±1})
    (hchain : w.IsChain (fun u v ↦ u * v ≠ 1)) :
    w.length ≤ w.prod.norm ∧ ∀ a ∈ w, a.norm ≤ w.prod.norm := by
  cases w with
  | nil => simp [norm_one]
  | cons u t =>
    have hu : 0 < u.norm := Nat.pos_of_ne_zero
      (fun hz ↦ hU.n0 (hwU u (by simp)) (norm_eq_zero.mp hz))
    have h := lengthWithPrefix hU t u hwU hchain [] [] u.toWord (by simp)
      (by simpa using (isReduced_toWord (x := u))) (by simpa using hu) (by
        intro v hv d
        cases t with
        | nil => simp at hv
        | cons v' ts =>
          simp only [List.head?_cons, Option.some.injEq] at hv
          subst v'
          have hhalf := (boundaryLen hU (hwU u (by simp)) (hwU v (by simp))
            (List.isChain_cons_cons.mp hchain).1 d).1
          simp only [List.length_nil, zero_add]
          omega)
    have hempty : (FreeGroup.mk ([] : List (X × Bool)) : FreeGroup X) = 1 := rfl
    simpa [hempty] using h

/-- If a list of elements from a Nielsen-reduced set and its inverses has no adjacent
cancellation, then the reduced norm of its product is at least the list length. -/
theorem norm_list_prod_ge_length
    (hU : IsNReduced U)
    (w : List (FreeGroup X))
    (hwU : ∀ u ∈ w, u ∈ U^{±1})
    (hchain : List.IsChain (fun u v ↦ u * v ≠ 1) w) :
    w.length ≤ w.prod.norm := by
  exact (productLengthBounds hU w hwU hchain).1

/-- In a noncancelling product of elements of a Nielsen-reduced set and its inverses,
the reduced norm of each factor is bounded by the reduced norm of the total product. -/
theorem norm_le_norm_list_prod_of_mem (hU : IsNReduced U) (w : List (FreeGroup X))
    (hwU : ∀ u ∈ w, u ∈ U^{±1})
    (hchain : List.IsChain (fun u v ↦ u * v ≠ 1) w)
    {u : FreeGroup X} (hu : u ∈ w) :
    norm u ≤ norm w.prod := by
  exact (productLengthBounds hU w hwU hchain).2 u hu

end FreeGroup.IsNReduced

end
