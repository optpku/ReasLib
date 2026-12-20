/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import ReasLib.Data.Int.BigOperators
import ReasLib.NumberTheory.Nat.FinsetGcd
import ReasLib.NumberTheory.Nat.NonnegativeCombination

/-!
# Additive closure and coprimality for return times

An additively closed set of natural numbers contains all sufficiently large
naturals if it contains a finite set of positive naturals with gcd one.
This criterion applies to eventual return times.
-/

open Finset

namespace Nat

/-- A set of natural numbers is closed under addition if it contains the sum
of any two of its members. -/
class ClosedUnderAdd (A : Set ℕ) : Prop where
  closed_under_add : ∀ ⦃a b⦄, a ∈ A → b ∈ A → a + b ∈ A

namespace ClosedUnderAdd

variable {A : Set ℕ}

/-- Every positive natural multiple of a member of an additively closed set
is in the set. -/
lemma mul_mem [ClosedUnderAdd A] {x : ℕ} (hx : x ∈ A) :
    ∀ n : ℕ, 0 < n → n * x ∈ A := by
  have hA := (inferInstance : ClosedUnderAdd A).closed_under_add
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
      intro _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hx
      · simpa [Nat.succ_mul] using hA (ih hn) hx

/-- A nonempty finite sum of positive multiples of members of an additively
closed set belongs to the set. -/
lemma lincomb_mem
  [ClosedUnderAdd A] (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℕ):
  (∀ i ∈ s, i ∈ A ∧ 0 < f i) → (s.sum fun i => i * f i) ∈ A := by
  have hA := (inferInstance : ClosedUnderAdd A).closed_under_add
  refine Nonempty.cons_induction ?singleton ?cons hs
  case singleton =>
    intro a ha
    have : a ∈ ({a} : Finset ℕ) := by simp
    obtain ⟨ha, hfa⟩ := ha a this
    simp
    rw [mul_comm]
    exact mul_mem ha (f a) hfa
  case cons =>
    intro a s ha hs hbase hnew
    rw [Finset.cons_eq_insert] at hnew ⊢
    rw [Finset.sum_insert ha]
    apply hA
    · obtain ⟨ha_mem, hfa⟩ := hnew a (Finset.mem_insert_self a s)
      rw [mul_comm]
      exact mul_mem ha_mem (f a) hfa
    · exact hbase (fun i hi => hnew i (Finset.mem_insert_of_mem hi))

end ClosedUnderAdd

/-- A set of natural numbers contains a nonempty finite subset of positive
elements with gcd one. -/
class FiniteGCDOne (A : Set ℕ) : Prop where
  finite_gcd_one : ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ A ∧ s.gcd id = 1 ∧ 0 ∉ s ∧ s.Nonempty

/-- An additively closed set containing a nonempty finite subset of positive
naturals with gcd one contains every natural number from some threshold onward. -/
theorem all_but_finite_of_closed_under_add_and_gcd_one
    {A : Set ℕ} [ClosedUnderAdd A] [FiniteGCDOne A] :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n ∈ A := by
  obtain ⟨s, hsa, hgcd, _, _⟩ := FiniteGCDOne.finite_gcd_one (A := A)
  have hdiv : Nat.setGcd A ∣ s.gcd id :=
    Finset.dvd_gcd (fun i hi => Nat.setGcd_dvd_of_mem (hsa hi))
  rw [hgcd] at hdiv
  have hsetGcd : Nat.setGcd A = 1 := Nat.dvd_one.mp hdiv
  obtain ⟨k, hk⟩ := Nat.exists_ge_mem_of_setGcd_dvd A (ClosedUnderAdd.closed_under_add (A := A))
  exact ⟨k, fun n hn => hk n hn (by simp [hsetGcd])⟩

end Nat

/-- A finset cons can be expressed using union with a singleton. -/
lemma cons_eq_union (s : Finset ℕ) (e : ℕ) (h : e ∉ s) :
    Finset.cons e s h = s ∪ {e} := by
  ext i
  simp [or_comm]

namespace Nat

/-- The integer linear combination for the gcd of a nonempty finset of naturals. -/
theorem xgcd_finset {s : Finset ℕ} (_hs : s.Nonempty) :
    ∃ c : ℕ → ℤ, s.gcd id = s.sum (fun i => i * c i) :=
  Finset.exists_sum_mul_eq_natCast_gcd s id

namespace Int

/-- The Nat-indexed nonempty specialization of integer sum truncation. -/
theorem toNat_sum (s : Finset ℕ) (_hs : s.Nonempty) (f : ℕ → ℤ) :
    (∀ i ∈ s, 0 ≤ f i) → (s.sum f).toNat = s.sum (fun i => (f i).toNat) :=
  _root_.Int.toNat_sum s f

end Int
end Nat
