/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Geometry.Convex.Conic
import Mathlib.Analysis.Normed.Group.Bounded
public import ReasLib.Analysis.Convex.Cone
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Bounded cones and linear functionals

A bounded cone of real coordinate vectors is the singleton containing zero. If a dot
product functional is bounded above on a cone, it is nonpositive throughout the cone,
and its supremum on a nonempty cone is zero.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 11.
-/

public section

/-- A bounded cone in `ℝ^n` consists of the zero vector alone. -/
theorem Conic.IsCone.eq_singleton_zero_of_isBounded
    {n : ℕ} {C : Set (Fin n → ℝ)} [Conic.IsCone ℝ C] (hC : Bornology.IsBounded C) :
    C = {0} := by
  have hzero : (0 : Fin n → ℝ) ∈ C := Conic.IsCone.zero_mem (R := ℝ)
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  have hR_nonneg : 0 ≤ R := by simpa using hR 0 hzero
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    -- A nonzero vector can be scaled past the bound.
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have ht_nonneg : 0 ≤ R / ‖x‖ + 1 :=
      add_nonneg (div_nonneg hR_nonneg hx_norm_pos.le) zero_le_one
    have htx_mem : ((R / ‖x‖ + 1) • x) ∈ C :=
      Conic.IsCone.smul_mem' (R := ℝ) hx ht_nonneg
    have htx_bound := hR _ htx_mem
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg, add_mul, one_mul,
      div_mul_cancel₀ _ hx_norm_pos.ne'] at htx_bound
    exact (not_le_of_gt (lt_add_of_pos_right R hx_norm_pos)) htx_bound
  · rintro rfl
    exact hzero

open scoped Matrix

/-- If `x ⬝ᵥ b ≤ β` for all `x ∈ C`, then `((fun x ↦ x ⬝ᵥ b) '' C)` is bounded above. -/
lemma bddAbove_image_dotProduct_of_forall_le {n : Nat} {C : Set (Fin n → Real)}
    (b : Fin n → Real) (β : Real) (h : ∀ x, x ∈ C → x ⬝ᵥ b ≤ β) :
    BddAbove ((fun x : Fin n → Real => x ⬝ᵥ b) '' C) := by
  refine ⟨β, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact h x hx

/-- On a cone, a dot-product bounded above must be nonpositive everywhere. -/
lemma IsConeSet.dotProduct_le_zero_of_bddAbove {n : Nat} {C : Set (Fin n → Real)}
    (hcone : IsConeSet n C) {b : Fin n → Real}
    (hbdd : BddAbove ((fun x : Fin n → Real => x ⬝ᵥ b) '' C)) :
    ∀ x, x ∈ C → x ⬝ᵥ b ≤ 0 := by
  classical
  rcases hbdd with ⟨M, hM⟩
  intro x hxC
  by_contra hxle
  have hxpos : 0 < x ⬝ᵥ b := lt_of_not_ge (by simpa using hxle)
  have hxne : x ⬝ᵥ b ≠ 0 := ne_of_gt hxpos
  let t : Real := (|M| + 1) / (x ⬝ᵥ b)
  have htpos : 0 < t := by
    have hnumpos : 0 < |M| + 1 := by
      have : 0 ≤ |M| := abs_nonneg M
      linarith
    exact div_pos hnumpos hxpos
  have htxC : t • x ∈ C := hcone x hxC t htpos
  have hleM : (t • x) ⬝ᵥ b ≤ M := by
    have : (t • x) ⬝ᵥ b ∈ (fun y : Fin n → Real => y ⬝ᵥ b) '' C := ⟨t • x, htxC, rfl⟩
    exact hM this
  have hdot : (t • x) ⬝ᵥ b = t * (x ⬝ᵥ b) := by
    simp [smul_dotProduct]
  have htdot : t * (x ⬝ᵥ b) = |M| + 1 := by
    simp [t, div_eq_mul_inv, hxne]
  have htxdot : (t • x) ⬝ᵥ b = |M| + 1 := by
    simpa [hdot] using htdot
  have hMlt : M < |M| + 1 := by
    have hMle : M ≤ |M| := le_abs_self M
    have habslt : |M| < |M| + 1 := lt_add_of_pos_right _ (by norm_num)
    exact lt_of_le_of_lt hMle habslt
  have : M < (t • x) ⬝ᵥ b := by simpa [htxdot] using hMlt
  exact (not_lt_of_ge hleM) this

/-- For a nonempty cone, a bounded-above dot-product has supremum `0`. -/
lemma IsConeSet.sSup_image_dotProduct_eq_zero {n : Nat} {C : Set (Fin n → Real)}
    (hCne : C.Nonempty) (hcone : IsConeSet n C) (b : Fin n → Real)
    (hbdd : BddAbove ((fun x : Fin n → Real => x ⬝ᵥ b) '' C)) :
    sSup ((fun x : Fin n → Real => x ⬝ᵥ b) '' C) = (0 : Real) := by
  classical
  set S : Set Real := (fun x : Fin n → Real => x ⬝ᵥ b) '' C
  have hSne : S.Nonempty := by
    rcases hCne with ⟨x0, hx0⟩
    exact ⟨x0 ⬝ᵥ b, ⟨x0, hx0, rfl⟩⟩
  have hle0 : ∀ a ∈ S, a ≤ (0 : Real) := by
    intro a ha
    rcases ha with ⟨x, hx, rfl⟩
    exact IsConeSet.dotProduct_le_zero_of_bddAbove (n := n) (C := C) hcone (b := b)
      hbdd x hx
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hSne hle0 ?_
  intro w hw
  rcases hCne with ⟨x0, hx0⟩
  have hx0le0 : x0 ⬝ᵥ b ≤ 0 :=
    IsConeSet.dotProduct_le_zero_of_bddAbove (n := n) (C := C) hcone (b := b) hbdd x0
      hx0
  rcases lt_or_eq_of_le hx0le0 with hx0lt | hx0eq
  · -- If `x0 ⬝ᵥ b < 0`, scale `x0` to get a value strictly between `w` and `0`.
    let t : Real := w / (2 * (x0 ⬝ᵥ b))
    have htpos : 0 < t := by
      have hdenneg : 2 * (x0 ⬝ᵥ b) < 0 := mul_neg_of_pos_of_neg (by norm_num) hx0lt
      exact div_pos_of_neg_of_neg hw hdenneg
    have htx0C : t • x0 ∈ C := hcone x0 hx0 t htpos
    refine ⟨(t • x0) ⬝ᵥ b, ⟨t • x0, htx0C, rfl⟩, ?_⟩
    have hdot : (t • x0) ⬝ᵥ b = t * (x0 ⬝ᵥ b) := by
      simp [smul_dotProduct]
    have hx0ne : x0 ⬝ᵥ b ≠ 0 := ne_of_lt hx0lt
    have hmul : t * (x0 ⬝ᵥ b) = w / 2 := by
      simp [t, div_eq_mul_inv, hx0ne, mul_left_comm, mul_comm]
    have hdot' : (t • x0) ⬝ᵥ b = w / 2 := by
      simpa [hdot] using hmul
    have hwlt : w < w / 2 := by nlinarith
    simpa [hdot'] using hwlt
  · -- If `x0 ⬝ᵥ b = 0`, then `0 ∈ S`, so any `w < 0` is below some point of `S`.
    refine ⟨x0 ⬝ᵥ b, ⟨x0, hx0, rfl⟩, ?_⟩
    simpa [hx0eq] using hw
