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

public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Multiset product identities

The erasure sum adds the products obtained by omitting one occurrence at a time.
We also give formulas for extracting a constant from a product and clearing
denominators in products and sums of reciprocals.
-/

public section

namespace Multiset

section CommSemiring

variable {R : Type*} [CommSemiring R]

open scoped Classical in
/-- The sum of the products obtained by erasing one occurrence at a time, with multiplicity.
It is the denominator-cleared form of the product times the sum of reciprocals, and is
defined even when some entries vanish. -/
@[expose] noncomputable def sumEraseProd (s : Multiset R) : R :=
  (s.map (fun j => (s.erase j).prod)).sum

/-- The empty multiset has no occurrences to erase, so its erasure sum is zero. -/
@[simp] theorem sumEraseProd_zero : sumEraseProd (0 : Multiset R) = 0 := by
  simp [sumEraseProd]

open scoped Classical in
/-- Erasing the head contributes the product of the tail. Every erasure in the
tail contributes its product multiplied by the head. -/
theorem sumEraseProd_cons (v : R) (t : Multiset R) :
    sumEraseProd (v ::ₘ t) = t.prod + v * sumEraseProd t := by
  simp only [sumEraseProd, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro j hj
  rw [Multiset.erase_cons_tail_of_mem hj, Multiset.prod_cons]

end CommSemiring

/-- For a multiset of nonzero field elements, multiplying the sum of their
reciprocals by their product gives the sum of products omitting one occurrence. -/
theorem prod_mul_sum_inv {K : Type*} [Field K] (s : Multiset K)
    (hs : ∀ w ∈ s, w ≠ 0) : s.prod * (s.map (fun w => w⁻¹)).sum = sumEraseProd s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v t ih =>
    have hv := hs v (Multiset.mem_cons_self v t)
    have ht : ∀ u ∈ t, u ≠ 0 := fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, sumEraseProd_cons,
      ← ih ht, mul_add]
    calc
      (v * t.prod) * v⁻¹ + (v * t.prod) * (t.map (fun w => w⁻¹)).sum =
          (v * v⁻¹) * t.prod + v * (t.prod * (t.map (fun w => w⁻¹)).sum) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hv, one_mul]

/-- Let `Zs` and `Qi` be multisets of nonzero field elements and let the cast of `n`
be nonzero. If the product of `Zs` equals `n` times the product of `Qi` and twice the
erasure sum of `Zs` equals `n` times the erasure sum of `Qi`, the reciprocal sum of
`Qi` equals twice that of `Zs`. -/
theorem sum_inv_eq_two_mul_of_prod_eq_natCast {K : Type*} [Field K]
    {n : ℕ} {Zs Qi : Multiset K} (hn0 : (n : K) ≠ 0)
    (hZ : ∀ u ∈ Zs, u ≠ 0) (hQ : ∀ u ∈ Qi, u ≠ 0)
    (hI : Zs.prod = (n : K) * Qi.prod)
    (hII : 2 * sumEraseProd Zs = (n : K) * sumEraseProd Qi) :
    (Qi.map (fun u => u⁻¹)).sum = 2 * (Zs.map (fun u => u⁻¹)).sum := by
  have hQ0 : Qi.prod ≠ 0 := Multiset.prod_ne_zero fun h => hQ 0 h rfl
  have h1 := prod_mul_sum_inv Zs hZ
  have h2 := prod_mul_sum_inv Qi hQ
  have h : (n : K) * Qi.prod * (2 * (Zs.map (fun u => u⁻¹)).sum)
      = (n : K) * Qi.prod * (Qi.map (fun u => u⁻¹)).sum := by
    linear_combination (-2 * (Zs.map (fun u => u⁻¹)).sum) * hI
      + 2 * h1 + hII - (n : K) * h2
  exact (mul_left_cancel₀ (mul_ne_zero hn0 hQ0) h).symm

/-- Multiplying every mapped entry by a constant multiplies the product by that
constant to the power of the multiset cardinality. -/
theorem prod_map_const_mul {ι M : Type*} [CommMonoid M] (b : M) (s : Multiset ι) (f : ι → M) :
    (s.map (fun v => b * f v)).prod = b ^ s.card * (s.map f).prod := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

/-- For a multiset of nonzero entries, the product of its inverses times its
original product is one. -/
theorem prod_map_inv_mul_prod {G : Type*} [CommGroupWithZero G] (q : Multiset G)
    (hq : ∀ v ∈ q, v ≠ 0) :
    (q.map (fun v => v⁻¹)).prod * q.prod = 1 := by
  calc
    (q.map (fun v => v⁻¹)).prod * q.prod = (q.map (fun v => v⁻¹ * v)).prod := by
      rw [Multiset.prod_map_mul, Multiset.map_id']
    _ = (q.map (fun _ => (1 : G))).prod := by
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun v hv => inv_mul_cancel₀ (hq v hv))
    _ = 1 := by simp

/-- For nonzero entries `v`, multiplying the product of `v⁻¹ - a` by the product
of the entries gives the product of `1 - a * v`. -/
theorem prod_map_inv_sub_mul_prod {K : Type*} [Field K] {a : K} (q : Multiset K)
    (hq : ∀ v ∈ q, v ≠ 0) :
    (q.map (fun v => v⁻¹ - a)).prod * q.prod = (q.map (fun v => 1 - a * v)).prod := by
  calc
    (q.map (fun v => v⁻¹ - a)).prod * q.prod =
        (q.map (fun v => (v⁻¹ - a) * v)).prod := by
      rw [Multiset.prod_map_mul, Multiset.map_id']
    _ = (q.map (fun v => 1 - a * v)).prod := by
      refine congrArg Multiset.prod (Multiset.map_congr rfl ?_)
      intro v hv
      rw [sub_mul, inv_mul_cancel₀ (hq v hv)]

end Multiset
