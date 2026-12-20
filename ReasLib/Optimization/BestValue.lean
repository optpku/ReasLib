/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fintype.Order

/-!
# Best objective value along a sequence

The running best value is the minimum objective value on the inclusive prefix
from iteration zero through the current iteration. It is attained and decreases
weakly as the prefix grows. If the objective values along the sequence are
antitone, the running minimum equals the current value.

For real-valued objectives, a monotone bound on each sampled objective gap in
terms of a radius also bounds the best gap in terms of the smallest sampled radius.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.1.2.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 8 and 10.
-/

@[expose] public section

universe u v

section

variable {E : Type u} {α : Type v} [LinearOrder α]

-- Proof sketch: the prefix index set `Finset.range (k + 1)` contains `0`, hence its image under
-- `n ↦ f (x n)` contains the initial objective value `f (x 0)`.
/-- The finite set of objective values attained up to iteration `k` is nonempty. -/
theorem objective_value_prefix_nonempty (f : E → α) (x : ℕ → E) (k : ℕ) :
    ((Finset.range (k + 1)).image fun n ↦ f (x n)).Nonempty := by
  -- The prefix always contains the initial index `0`.
  refine ⟨f (x 0), Finset.mem_image.mpr ?_⟩
  -- Map that initial index into the finite set of attained objective values.
  exact ⟨0, by simp, rfl⟩

/-- The best achieved function value at iteration `k` is the minimum of the
objective values `f (x^n)` over all indices `n = 0, 1, …, k`. -/
def best_achieved_function_value (f : E → α) (x : ℕ → E) (k : ℕ) : α :=
  ((Finset.range (k + 1)).image fun n ↦ f (x n)).min' (objective_value_prefix_nonempty f x k)

/-- Extending the prefix by one iterate takes the minimum of the previous best objective
value and the objective at the new iterate. -/
theorem best_achieved_function_value_succ (f : E → α) (x : ℕ → E) (k : ℕ) :
    best_achieved_function_value f x (k + 1) =
      min (best_achieved_function_value f x k) (f (x (k + 1))) := by
  have hprefix :
      (Finset.range (k + 1 + 1)).image (fun n ↦ f (x n)) =
        insert (f (x (k + 1))) ((Finset.range (k + 1)).image fun n ↦ f (x n)) := by
    rw [Finset.range_add_one, Finset.image_insert]
  simpa only [best_achieved_function_value, hprefix, min_comm] using
    Finset.min'_insert (f (x (k + 1))) ((Finset.range (k + 1)).image fun n ↦ f (x n))
      (objective_value_prefix_nonempty f x k)

/-- The best achieved function value through iteration `k` is the infimum over the
indices from zero through `k`, inclusive. -/
theorem best_achieved_function_value_eq_inf'
    (f : E → α) (x : ℕ → E) (k : ℕ) :
    best_achieved_function_value f x k =
      (Finset.range (k + 1)).inf' (by simp) (fun n ↦ f (x n)) := by
  rw [best_achieved_function_value, Finset.min'_eq_inf', Finset.inf'_image]
  rfl

/-- Each prefix objective value belongs to the image finset of all
objective values attained up to iteration `k`. -/
lemma objective_value_mem_prefix_image
    (f : E → α) (x : ℕ → E) {k n : ℕ} (hn : n ∈ Finset.range (k + 1)) :
    f (x n) ∈ ((Finset.range (k + 1)).image fun m ↦ f (x m)) := by
  -- Record that the value comes from the index `n` already lying in the prefix.
  exact Finset.mem_image.mpr ⟨n, hn, rfl⟩

-- Proof sketch: for `n ≤ k`, the value `f (x n)` belongs to the image of `Finset.range (k + 1)`.
-- Then apply `Finset.min'_le` to the defining finite set of attained objective values.
/-- The best achieved value up to iteration `k` is less than or equal to every objective value
attained by the first `k + 1` iterates. -/
theorem best_achieved_function_value_le_objective_value
    (f : E → α) (x : ℕ → E) (k n : ℕ) (hn : n ∈ Finset.range (k + 1)) :
    best_achieved_function_value f x k ≤ f (x n) := by
  -- Unfold the running minimum so the claim becomes the standard `Finset.min'` bound.
  unfold best_achieved_function_value
  -- Apply the minimum comparison to the member indexed by `n`.
  exact Finset.min'_le _ _ (objective_value_mem_prefix_image f x hn)


/-- The best achieved value through iteration `k` is bounded above by the current objective value. -/
theorem best_achieved_function_value_le_current (f : E → α) (x : ℕ → E) (k : ℕ) :
    best_achieved_function_value f x k ≤ f (x k) :=
  best_achieved_function_value_le_objective_value f x k k (by simp)

/-- If the objective values along `x` are antitone, the current objective value is
a lower bound for their minimum over indices `0, …, k`. -/
lemma current_le_best_achieved_function_value_of_antitone
    {φ : E → α} {x : ℕ → E} (hanti : Antitone (fun n ↦ φ (x n))) (k : ℕ) :
    φ (x k) ≤ best_achieved_function_value φ x k := by
  unfold best_achieved_function_value
  apply Finset.le_min'
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
  exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

/-- If the objective values along `x` are antitone, the current objective value
equals their minimum over indices `0, …, k`. -/
lemma current_eq_best_achieved_function_value_of_antitone
    {φ : E → α} {x : ℕ → E} (hanti : Antitone (fun n ↦ φ (x n))) (k : ℕ) :
    φ (x k) = best_achieved_function_value φ x k :=
  le_antisymm (current_le_best_achieved_function_value_of_antitone hanti k)
    (best_achieved_function_value_le_current φ x k)

/-- Extending the prefix of iterates from `k` to `k + 1` cannot increase the minimum
objective value attained in the prefix. -/
theorem best_achieved_function_value_antitone_step (f : E → α) (x : ℕ → E) (k : ℕ) :
    best_achieved_function_value f x (k + 1) ≤ best_achieved_function_value f x k := by
  unfold best_achieved_function_value
  apply Finset.min'_subset
  intro a ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
  exact objective_value_mem_prefix_image f x
    (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn)))

/-- The minimum objective value attained up to iteration `k` is the value at some
iterate indexed by `0, …, k`. -/
theorem best_achieved_function_value_exists_eq (f : E → α) (x : ℕ → E) (k : ℕ) :
    ∃ j : Fin (k + 1), f (x j) = best_achieved_function_value f x k := by
  have hmem : best_achieved_function_value f x k ∈
      ((Finset.range (k + 1)).image fun n ↦ f (x n)) :=
    Finset.min'_mem _ (objective_value_prefix_nonempty f x k)
  obtain ⟨n, hn, hvalue⟩ := Finset.mem_image.mp hmem
  exact ⟨⟨n, Finset.mem_range.mp hn⟩, hvalue⟩

end

/-- In a conditionally complete linear order, the minimum objective value attained up to
iteration `k` equals the indexed infimum over the first `k + 1` iterates. -/
theorem best_achieved_function_value_eq_iInf {E : Type u} {α : Type v}
    [ConditionallyCompleteLinearOrder α] (f : E → α) (x : ℕ → E) (k : ℕ) :
    best_achieved_function_value f x k = (⨅ j : Fin (k + 1), f (x j)) := by
  have hrange :
      (↑((Finset.range (k + 1)).image fun n ↦ f (x n)) : Set α) =
        Set.range (fun j : Fin (k + 1) ↦ f (x j)) := by
    ext a
    change a ∈ ((Finset.range (k + 1)).image fun n ↦ f (x n)) ↔
      a ∈ Set.range (fun j : Fin (k + 1) ↦ f (x j))
    constructor
    · intro ha
      obtain ⟨n, hn, hvalue⟩ := Finset.mem_image.mp ha
      exact ⟨⟨n, Finset.mem_range.mp hn⟩, hvalue⟩
    · rintro ⟨j, rfl⟩
      exact objective_value_mem_prefix_image f x (Finset.mem_range.mpr j.isLt)
  unfold best_achieved_function_value iInf
  rw [← (objective_value_prefix_nonempty f x k).csInf_eq_min', hrange]

/-- If each sampled objective gap `f (xSeq i) - f xStar` is bounded by `ω (radii i)` for
`0 ≤ i ≤ k`, the minimum objective value over that inclusive prefix minus `f xStar` is
bounded by `ω` of the minimum radius over the same prefix. The modulus `ω` is monotone
and may take the value `⊤`. The finite minima are attained, so applying the modulus to
the minimum radius gives the minimum of its values on the sampled radii. -/
theorem bestFunctionValueGapUpTo_le_modulusAtBestRadius {X : Type u}
    (f : X → ℝ) (ω : ℝ → WithTop ℝ) (hω_mono : Monotone ω)
    (xSeq : ℕ → X) (xStar : X) (radii : ℕ → ℝ) (k : ℕ)
    (hbound : ∀ i : Fin (k + 1), ↑(f (xSeq i) - f xStar) ≤ ω (radii i)) :
    ↑((⨅ i : Fin (k + 1), f (xSeq i)) - f xStar) ≤
      ω (⨅ i : Fin (k + 1), radii i) := by
  have hsub_mono : Monotone (fun y : ℝ ↦ (↑(y - f xStar) : WithTop ℝ)) := by
    intro a b hab
    exact WithTop.coe_le_coe.mpr (sub_le_sub_right hab (f xStar))
  calc
    (↑((⨅ i : Fin (k + 1), f (xSeq i)) - f xStar) : WithTop ℝ) =
        ⨅ i : Fin (k + 1), (↑(f (xSeq i) - f xStar) : WithTop ℝ) :=
      Finite.map_iInf_of_monotone (fun i : Fin (k + 1) ↦ f (xSeq i)) hsub_mono
    _ ≤ ⨅ i : Fin (k + 1), ω (radii i) := Finite.ciInf_mono hbound
    _ = ω (⨅ i : Fin (k + 1), radii i) :=
      (Finite.map_iInf_of_monotone (fun i : Fin (k + 1) ↦ radii i) hω_mono).symm

end
