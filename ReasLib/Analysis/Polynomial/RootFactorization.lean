/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Factorizations by complex roots

A complex polynomial factors over its root multiset, with one occurrence of a prescribed
root split off when desired. When the roots stay a positive distance from a center,
inverting their differences from that center gives a factorization in bounded reciprocal
coordinates, including for the derivative of a complex polynomial.
-/

public section

namespace Polynomial

/-- A positive-degree complex polynomial whose roots lie in the closed unit disk factors
into its leading coefficient, the linear factor at a prescribed root `a`, and the product
over the remaining `n - 1` roots in the disk, counted with multiplicity. -/
theorem exists_unitDisk_root_factorization {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {a : ℂ} (hpa : p.eval a = 0) :
    ∃ z : Multiset ℂ, z.card = n - 1 ∧ (∀ w ∈ z, ‖w‖ ≤ 1) ∧
      p = C p.leadingCoeff * ((X - C a) * (z.map (fun w => X - C w)).prod) := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = n := by
    rw [← hdeg]
    exact hsplit.natDegree_eq_card_roots.symm
  have hmem : a ∈ p.roots := by
    rw [mem_roots hp0]
    exact hpa
  obtain ⟨z, hz⟩ : ∃ z : Multiset ℂ, p.roots = a ::ₘ z :=
    ⟨p.roots.erase a, (Multiset.cons_erase hmem).symm⟩
  have hfac := hsplit.eq_prod_roots
  rw [hz] at hfac hcard
  refine ⟨z, ?_, ?_, ?_⟩
  · simp only [Multiset.card_cons] at hcard
    omega
  · intro w hw
    exact hroots w (by rw [hz]; exact Multiset.mem_cons_of_mem hw)
  · rwa [Multiset.map_cons, Multiset.prod_cons] at hfac

/-- If all roots of a nonzero complex polynomial `f` are at distance at least `r > 0`
from `a`, their reciprocal coordinates `(a - w)⁻¹` form a multiset of size `f.natDegree`.
Each coordinate is nonzero with norm at most `r⁻¹`, and replacing each coordinate `v`
by `a - v⁻¹` recovers the factors of `f`. -/
theorem exists_reciprocal_root_factorization {f : ℂ[X]} (hf : f ≠ 0) {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hsep : ∀ w : ℂ, f.eval w = 0 → r ≤ ‖w - a‖) :
    ∃ q : Multiset ℂ, q = f.roots.map (fun w => (a - w)⁻¹) ∧ q.card = f.natDegree ∧
      (∀ v ∈ q, v ≠ 0) ∧ (∀ v ∈ q, ‖v‖ ≤ r⁻¹) ∧
      f = C f.leadingCoeff * (q.map (fun v => X - C (a - v⁻¹))).prod := by
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hcard := hsplit.natDegree_eq_card_roots.symm
  have hfac := hsplit.eq_prod_roots
  -- Make the root multiset opaque before rewriting the factorization.
  obtain ⟨W, hW⟩ : ∃ W : Multiset ℂ, f.roots = W := ⟨_, rfl⟩
  rw [hW] at hfac hcard
  have hsep' : ∀ w ∈ W, r ≤ ‖a - w‖ := by
    intro w hw
    rw [norm_sub_rev]
    exact hsep w ((mem_roots hf).mp (by rwa [hW]))
  obtain ⟨q, hq⟩ : ∃ q : Multiset ℂ, q = W.map (fun w => (a - w)⁻¹) := ⟨_, rfl⟩
  have hback : q.map (fun v => a - v⁻¹) = W := by
    rw [hq, Multiset.map_map]
    have hid : ∀ w ∈ W, ((fun v => a - v⁻¹) ∘ (fun w => (a - w)⁻¹)) w = w := by
      intro w _
      simp only [Function.comp_apply, inv_inv]
      ring
    rw [Multiset.map_congr rfl hid, Multiset.map_id']
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW]
    exact hq
  · rw [hq, Multiset.card_map, hcard]
  · intro v hv
    rw [hq] at hv
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hv
    exact inv_ne_zero (norm_pos_iff.mp (hr.trans_le (hsep' w hw)))
  · intro v hv
    rw [hq] at hv
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hv
    rw [norm_inv]
    exact inv_anti₀ hr (hsep' w hw)
  · rw [← hback] at hfac
    rwa [Multiset.map_map] at hfac

/-- For a complex polynomial of degree `n ≥ 2` whose critical points are at distance at
least one from `a`, the derivative factors over the `n - 1` nonzero reciprocal coordinates
`(a - w)⁻¹` in the closed unit disk, with leading coefficient `n * p.leadingCoeff`. -/
theorem exists_reciprocal_derivative_factorization {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n) {a : ℂ}
    (hcrit : ∀ w : ℂ, (derivative p).eval w = 0 → 1 ≤ ‖w - a‖) :
    ∃ q : Multiset ℂ, q.card = n - 1 ∧ (∀ v ∈ q, ‖v‖ ≤ 1) ∧ (∀ v ∈ q, v ≠ 0) ∧
      derivative p = C ((n : ℂ) * p.leadingCoeff)
        * (q.map (fun v => X - C (a - v⁻¹))).prod := by
  have hdd : (derivative p).natDegree = n - 1 := by
    rw [natDegree_derivative p, hdeg]
  have hd0 : derivative p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdd
    omega
  have hlc : (derivative p).leadingCoeff = (n : ℂ) * p.leadingCoeff := by
    rw [leadingCoeff_derivative, hdeg, mul_comm]
  obtain ⟨q, _, hcard, hne, hnorm, hfac⟩ :=
    exists_reciprocal_root_factorization hd0 zero_lt_one hcrit
  rw [hdd] at hcard
  rw [hlc] at hfac
  exact ⟨q, hcard, by simpa only [inv_one] using hnorm, hne, hfac⟩

end Polynomial
