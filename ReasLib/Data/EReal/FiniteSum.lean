/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Xuran Sun, Qiming Dai, Yunfei Zhang, Yunxi Duan
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.EReal.Inv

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
