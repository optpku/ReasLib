/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximating real intervals and rays

A closed interval is the intersection of half-open intervals whose left endpoints
approach its left endpoint from below. A closed lower or upper ray is the union of
bounded intervals obtained by moving the other endpoint by increasing natural lengths.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

open Set

/-- A closed interval is the intersection of shrinking left-open,
right-closed intervals. -/
lemma Set.Icc_eq_iInter_Ioc_sub_inv_nat_succ {a b : ℝ} :
    Icc a b = ⋂ n : ℕ, Ioc (a - 1 / (n + 1 : ℝ)) b := by
  -- The lower bound is recovered by letting the left endpoint approach `a`.
  ext x
  constructor
  · intro hx
    simp only [mem_iInter, mem_Ioc]
    intro n
    constructor
    · have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by
        positivity
      linarith [hx.1, hpos]
    · exact hx.2
  · intro hx
    simp only [mem_iInter] at hx
    have hxb : x ≤ b := (hx 0).2
    have hxa : a ≤ x := by
      by_contra hax
      have hax' : 0 < a - x := sub_pos.2 (lt_of_not_ge hax)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hax'
      have hx_n := (hx n).1
      linarith
    exact ⟨hxa, hxb⟩

/-- A closed lower ray is the union of expanding left-open, right-closed intervals. -/
lemma iic_eq_iUnion_ioc_expanding (b : ℝ) :
    Iic b = ⋃ n : ℕ, Ioc (b - (n + 1 : ℝ)) b := by
  -- Move the left endpoint farther and farther to the left.
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (b - x)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [mem_Ioc]
    constructor
    · linarith
    · exact hx
  · intro hx
    rcases mem_iUnion.1 hx with ⟨n, hn⟩
    exact hn.2

/-- A closed lower ray is the union of expanding closed intervals. -/
lemma Set.Iic_eq_iUnion_Icc_sub_nat_succ (b : ℝ) :
    Iic b = ⋃ n : ℕ, Icc (b - (n + 1 : ℝ)) b := by
  -- Move the left endpoint farther and farther to the left.
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (b - x)
    refine mem_iUnion.2 ⟨n, ?_⟩
    constructor
    · linarith
    · exact hx
  · intro hx
    rcases mem_iUnion.1 hx with ⟨n, hn⟩
    exact hn.2

/-- A closed upper ray is the union of expanding `[a, b)` intervals. -/
lemma Set.Ici_eq_iUnion_Ico_add_nat_succ (a : ℝ) :
    Ici a = ⋃ n : ℕ, Ico a (a + (n + 1 : ℝ)) := by
  -- Move the right endpoint farther and farther to the right.
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
    refine mem_iUnion.2 ⟨n, ?_⟩
    constructor
    · exact hx
    · linarith
  · intro hx
    rcases mem_iUnion.1 hx with ⟨n, hn⟩
    exact hn.1
