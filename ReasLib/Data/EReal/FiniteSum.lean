/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Xuran Sun, Qiming Dai, Yunfei Zhang, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Real.FiniteSum

/-!
# Finite sums of extended reals

These lemmas track when a finite sum avoids either infinity and when a summand of
positive infinity forces the whole sum to be positive infinity. If all summands are
finite, the sum is the coercion of the sum of their real values.

The module also treats negation and nonnegative scaling under finiteness hypotheses,
and splits a real upper bound on a nonempty sum into real upper bounds for the
individual summands whose sum equals the original bound.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapters 8 and 9.
* Amir Beck, *First-Order Methods in Optimization*, Chapter 8.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 4, 5, 9, and 17.
-/

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

/-- Coercing a finite real sum to the extended reals equals the sum of the coerced terms. -/
lemma ereal_coe_sum {κ : Type*} (s : Finset κ) (φ : κ → ℝ) :
    (((∑ i ∈ s, φ i : ℝ) : EReal)) = ∑ i ∈ s, ((φ i : ℝ) : EReal) := by
  classical
  -- Induct over the finite set and push the coercion through one inserted term at a time.
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, hs]

/-- Non-`⊤` is preserved by finite sums. -/
lemma EReal.finset_sum_ne_top {α : Type*} (s : Finset α)
    (f : α → EReal) (h : ∀ a ∈ s, f a ≠ (⊤ : EReal)) : s.sum f ≠ (⊤ : EReal) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h
    simp
  · intro a s ha hs h
    have hfa : f a ≠ (⊤ : EReal) := h a (by simp [ha])
    have hsum : s.sum f ≠ (⊤ : EReal) := hs (by
      intro b hb
      exact h b (by simp [hb]))
    simpa [Finset.sum_insert, ha] using EReal.add_ne_top hfa hsum

/-- A finite sum of extended-real terms is never `⊥` when no summand is
`⊥`. -/
lemma EReal.finset_sum_ne_bot {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) :
    Finset.sum s φ ≠ ⊥ := by
  classical
  revert hφ
  refine Finset.induction_on s ?_ ?_
  · intro hφ
    simp
  · intro a s ha hs hφ
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    refine ⟨hφ a (by simp), hs ?_⟩
    intro i hi
    exact hφ i (by simp [hi])

/-- Negation commutes with a finite sum of extended reals when every summand avoids `⊥`. -/
theorem EReal.sum_neg_eq_neg_sum_of_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (∑ i ∈ s, -f i) = -(∑ i ∈ s, f i) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i s hi ih hf
    have htail : ∀ j ∈ s, f j ≠ ⊥ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih htail]
    exact (EReal.neg_add (Or.inl (hf i (Finset.mem_insert_self i s)))
      (Or.inr (EReal.finset_sum_ne_bot s f htail))).symm

/-- A sum over a finite type of values in `]-∞,+∞]` still lies in `]-∞,+∞]`. -/
theorem EReal.fintype_sum_mem_Ioi_bot {I : Type*} [Fintype I]
    (a : I → Set.Ioi (⊥ : EReal)) : (∑ i, (a i : EReal)) ∈ Set.Ioi (⊥ : EReal) :=
  bot_lt_iff_ne_bot.mpr <|
    EReal.finset_sum_ne_bot Finset.univ (fun i ↦ (a i : EReal)) (fun i _ ↦ (a i).2.ne')

/-- An extended-real finite sum whose summands avoid both infinities equals the coercion
of the sum of their real values. -/
lemma EReal.finset_sum_eq_coe_sum_toReal {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (h_top : ∀ i ∈ s, φ i ≠ ⊤) (h_bot : ∀ i ∈ s, φ i ≠ ⊥) :
    s.sum φ = ((s.sum (fun i ↦ (φ i).toReal) : ℝ) : EReal) := by
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ (EReal.coe_toReal (h_top i hi) (h_bot i hi)).symm)

/-- A finite sum of extended-real values is strictly below top whenever every summand is strictly below top. -/
lemma ereal_sum_lt_top {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i < ⊤) :
    (∑ i ∈ s, φ i) < ⊤ := by
  classical
  revert hφ
  refine Finset.induction_on s ?_ ?_
  · intro hφ
    simp
  · intro a s ha hs hφ
    have ha_top : φ a < ⊤ := hφ a (by simp)
    have hs_top : (∑ i ∈ s, φ i) < ⊤ := hs (fun i hi ↦ hφ i (by simp [hi]))
    -- Adding one more finite head term keeps the finite sum finite.
    rw [Finset.sum_insert ha]
    exact EReal.add_lt_top (lt_top_iff_ne_top.mp ha_top) (lt_top_iff_ne_top.mp hs_top)

/-- A nonnegative finite `EReal` scalar distributes across a finite
sum. -/
lemma EReal.mul_finset_sum_of_nonneg_of_ne_top {I : Type v}
    (a : EReal) (ha_nonneg : 0 ≤ a) (ha_ne_top : a ≠ ⊤) (s : Finset I) (b : I → EReal) :
    a * s.sum b = s.sum (fun i ↦ a * b i) := by
  classical
  -- This is the finite-sum induction form of `EReal.left_distrib_of_nonneg_of_ne_top`.
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s his ih
    rw [Finset.sum_insert his, Finset.sum_insert his,
      EReal.left_distrib_of_nonneg_of_ne_top ha_nonneg ha_ne_top, ih]

/-- A finite sum of real-coe values in `EReal` is the coe of the real sum. -/
lemma ereal_sum_coe {ι : Type*} (s : Finset ι) (r : ι → Real) :
    s.sum (fun i => ((r i : Real) : EReal)) = ((s.sum r : Real) : EReal) := by
  exact (ereal_coe_sum s r).symm

/-- Pointwise order is preserved by finite sums with the same nonnegative real
weights on both extended-real families. -/
theorem EReal.sum_mul_le_sum_mul_of_nonneg {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (f g : ι → EReal) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∑ i ∈ s, (w i : EReal) * f i) ≤ ∑ i ∈ s, (w i : EReal) * g i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfg i hi) (EReal.coe_nonneg.mpr (hw i hi))

/-- A finite sum is `⊤` if one term is `⊤` and all terms are not `⊥`. -/
lemma sum_eq_top_of_term_top {ι : Type*} (s : Finset ι) (f : ι → EReal) {i : ι}
    (hi : i ∈ s) (htop : f i = ⊤) (hbot : ∀ j ∈ s, f j ≠ ⊥) :
    s.sum f = ⊤ := by
  classical
  have hsum :=
    (Finset.add_sum_erase (s := s) (f := f) (a := i) (h := hi))
  have hsum_ne_bot :
      (s.erase i).sum f ≠ ⊥ := by
    refine EReal.finset_sum_ne_bot (s.erase i) f ?_
    intro j hj
    have hj' : j ∈ s := (Finset.mem_erase.mp hj).2
    exact hbot j hj'
  calc
    s.sum f = f i + (s.erase i).sum f := by
      simpa using hsum.symm
    _ = ⊤ := by
      simpa [htop] using (EReal.top_add_of_ne_bot hsum_ne_bot)

/-- A finite sum of values in `]-∞,+∞]` is `+∞` whenever a summand is `+∞`. -/
theorem EReal.finset_sum_eq_top_of_mem_eq_top {ι : Type*} (s : Finset ι)
    (a : ι → Set.Ioi (⊥ : EReal)) {i : ι} (hi : i ∈ s) (hai : (a i : EReal) = ⊤) :
    s.sum (fun j ↦ (a j : EReal)) = ⊤ :=
  sum_eq_top_of_term_top s (fun j ↦ (a j : EReal)) hi hai (fun j _ ↦ (a j).2.ne')

/-- Split a real upper bound on an `EReal` sum into componentwise real bounds. -/
lemma EReal.exists_real_sum_eq_of_sum_le {m : Nat} (hm : 0 < m) {β : Fin m → EReal} {α : Real}
    (hbot : ∀ i, β i ≠ (⊥ : EReal))
    (hβ : (Finset.univ.sum (fun i => β i)) ≤ (α : EReal)) :
    ∃ a : Fin m → Real,
      (∀ i, β i ≤ (a i : EReal)) ∧
      (Finset.univ.sum (fun i => a i) = α) := by
  classical
  have hnot_top : ∀ i, β i ≠ (⊤ : EReal) := by
    intro i hi
    have hsum := sum_eq_top_of_term_top Finset.univ β (Finset.mem_univ i) hi
      (fun j _ => hbot j)
    rw [hsum] at hβ
    exact (not_le_of_gt (EReal.coe_lt_top α)) hβ
  let b : Fin m → Real := fun i => (β i).toReal
  have hsum_le : Finset.univ.sum b ≤ α := by
    rw [EReal.finset_sum_eq_coe_sum_toReal Finset.univ β
      (fun i _ => hnot_top i) (fun i _ => hbot i)] at hβ
    exact EReal.coe_le_coe_iff.mp hβ
  let i0 : Fin m := ⟨0, hm⟩
  let a : Fin m → Real :=
    fun i => if i = i0 then b i + (α - Finset.univ.sum (fun j => b j)) else b i
  have hsum_a : Finset.univ.sum (fun i => a i) = α := by
    have hsum_a' :
        Finset.univ.sum (fun i => a i) =
          a i0 + (Finset.univ.erase i0).sum (fun i => a i) := by
      symm
      exact
        (Finset.add_sum_erase (s := Finset.univ) (f := fun i => a i) (a := i0) (by simp))
    have hsum_erase :
        (Finset.univ.erase i0).sum (fun i => a i) =
          (Finset.univ.erase i0).sum (fun i => b i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [a, hne]
    have hsum_b :
        Finset.univ.sum (fun i => b i) =
          b i0 + (Finset.univ.erase i0).sum (fun i => b i) := by
      symm
      exact
        (Finset.add_sum_erase (s := Finset.univ) (f := fun i => b i) (a := i0) (by simp))
    calc
      Finset.univ.sum (fun i => a i) =
          a i0 + (Finset.univ.erase i0).sum (fun i => a i) := hsum_a'
      _ = a i0 + (Finset.univ.erase i0).sum (fun i => b i) := by
        simp [hsum_erase]
      _ = (b i0 + (α - Finset.univ.sum (fun j => b j))) +
            (Finset.univ.erase i0).sum (fun i => b i) := by
        simp [a]
      _ = (b i0 + (Finset.univ.erase i0).sum (fun i => b i)) +
            (α - Finset.univ.sum (fun j => b j)) := by
        ring
      _ = (Finset.univ.sum (fun i => b i)) +
            (α - Finset.univ.sum (fun j => b j)) := by
        rw [hsum_b]
      _ = α := by
        linarith
  refine ⟨a, ?_, hsum_a⟩
  intro i
  by_cases h : i = i0
  · subst i
    have hle : b i0 ≤ b i0 + (α - Finset.univ.sum (fun j => b j)) := by
      linarith
    have hle' :
        ((b i0) : EReal) ≤ ((b i0 + (α - Finset.univ.sum (fun j => b j))) : Real) := by
      exact (EReal.coe_le_coe_iff).2 hle
    have hβi0 : β i0 = (b i0 : EReal) := (EReal.coe_toReal (hnot_top i0) (hbot i0)).symm
    simpa [a, hβi0] using hle'
  · have hle : β i ≤ (b i : EReal) := EReal.le_coe_toReal (hnot_top i)
    simpa [a, h] using hle

/-- A finite sum of extended reals that avoid both infinities exceeds a real threshold
exactly when the sum of their real values does. -/
lemma EReal.coe_lt_fintype_sum_iff {ι : Type*} [Fintype ι] {β : ι → EReal} {α : Real}
    (hnot_top : ∀ i, β i ≠ (⊤ : EReal))
    (hnot_bot : ∀ i, β i ≠ (⊥ : EReal)) :
    (Finset.univ.sum (fun i => β i) > (α : EReal)) ↔
      (Finset.univ.sum (fun i => (β i).toReal) > α) := by
  rw [EReal.finset_sum_eq_coe_sum_toReal Finset.univ β
    (fun i _ => hnot_top i) (fun i _ => hnot_bot i)]
  exact EReal.coe_lt_coe_iff

/-- For finite extended-real summands, a gap at one index exceeding the total slack
at the other indices forces the extended-real sum above the real comparison sum. -/
lemma EReal.coe_sum_lt_sum_of_slack_lt_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → EReal}
    {b ε : ι → Real} {i0 : ι}
    (hnot_top : ∀ i, β i ≠ (⊤ : EReal)) (hnot_bot : ∀ i, β i ≠ (⊥ : EReal))
    (hgt : β i0 > (b i0 : EReal))
    (hslack : ∀ i ≠ i0, β i ≥ ((b i - ε i : Real) : EReal))
    (hε : (Finset.univ.erase i0).sum (fun i => ε i) < (β i0).toReal - b i0) :
    Finset.univ.sum (fun i => β i) > (Finset.univ.sum (fun i => b i) : EReal) := by
  have hcoe (i : ι) : ((β i).toReal : EReal) = β i := EReal.coe_toReal (hnot_top i) (hnot_bot i)
  rw [EReal.finset_sum_eq_coe_sum_toReal Finset.univ β
    (fun i _ => hnot_top i) (fun i _ => hnot_bot i), ereal_sum_coe]
  apply EReal.coe_lt_coe_iff.mpr
  refine Real.sum_lt_sum_of_slack_lt_gap ?_ ?_ hε
  · apply EReal.coe_lt_coe_iff.mp
    simpa only [hcoe] using hgt
  · intro i hi
    apply EReal.coe_le_coe_iff.mp
    simpa only [hcoe] using hslack i hi

/-- If values on a finite set avoid `⊥` and their sum with strictly positive real
weights avoids `⊤`, every value on the set avoids `⊤`. -/
theorem EReal.ne_top_of_pos_weighted_sum_ne_top {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (f : ι → EReal) (hw : ∀ i ∈ s, 0 < w i)
    (hf : ∀ i ∈ s, f i ≠ ⊥) (hs : (∑ i ∈ s, (w i : EReal) * f i) ≠ ⊤) :
    ∀ i ∈ s, f i ≠ ⊤ := by
  intro i hi htop
  apply hs
  refine sum_eq_top_of_term_top s (fun j => (w j : EReal) * f j) hi ?_ ?_
  · rw [htop]
    exact EReal.mul_top_of_pos (EReal.coe_pos.mpr (hw i hi))
  · intro j hj
    exact (EReal.mul_ne_bot _ _).2
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hf j hj), Or.inl (EReal.coe_ne_top _),
        Or.inl (EReal.coe_nonneg.mpr (hw j hj).le)⟩
