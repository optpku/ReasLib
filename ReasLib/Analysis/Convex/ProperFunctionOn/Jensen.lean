/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-point Jensen convexity for proper functions

The explicit Jensen condition bounds the value at a convex combination
of two points by the same combination of their extended-real function
values. Together with avoidance of negative infinity and finiteness
somewhere, this condition is equivalent on a real coordinate space
to proper convexity defined via the epigraph.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 25.
-/

@[expose] public section

namespace ERealFunction

/-- Properness with two-point Jensen convexity for a real vector space valued in the extended
reals. The function avoids negative infinity and is finite somewhere. -/
def ProperJensenConvex {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → EReal) : Prop :=
  ((∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤) ∧
    ∀ ⦃x y : V⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y

/-- A coordinate function satisfying properness and the two-point Jensen inequality is proper
convex on the whole space. -/
lemma properConvexFunctionOn_univ_of_properJensenConvex
    {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperJensenConvex f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
  refine ⟨?_, ?_, ?_⟩
  · -- The Jensen-style convexity data is exactly the segment inequality on `univ`.
    refine
      (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
        (hC := convex_univ) (hnotbot := ?_)).2 ?_
    · intro x hx
      simpa using hf.1.1 x
    · intro x hx y hy t ht0 ht1
      have hJensen := hf.2
      have hseg :=
        hJensen (x := x) (y := y) (a := 1 - t) (b := t)
          (sub_nonneg.mpr (le_of_lt ht1)) (le_of_lt ht0) (by ring)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hseg
  · rcases hf.1.2 with ⟨x, hx⟩
    refine ⟨(x, (f x).toReal), ?_⟩
    exact
      (mem_epigraph_univ_iff (f := f)).2
        (by simpa [EReal.coe_toReal hx (hf.1.1 x)])
  · intro x hx
    simpa using hf.1.1 x

/-- A proper convex coordinate function on the whole space satisfies the two-point Jensen
inequality, avoids negative infinity, and has a finite point. -/
lemma properJensenConvex_of_properConvexFunctionOn_univ
    {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hfProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ProperJensenConvex f := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro x
      exact hfProper.2.2 x (by simp)
    · rcases hfProper.2.1 with ⟨p, hp⟩
      refine ⟨p.1, ?_⟩
      exact ne_of_lt (lt_of_le_of_lt hp.2 (by simp))
  · intro x y a b ha hb hab
    have hnotbot : ∀ z : Fin n → ℝ, f z ≠ (⊥ : EReal) := by
      intro z
      exact hfProper.2.2 z (by simp)
    let w : Fin 2 → ℝ := fun i ↦ Fin.cases a (fun _ ↦ b) i
    let z : Fin 2 → Fin n → ℝ := fun i ↦ Fin.cases x (fun _ ↦ y) i
    have hw : ∀ i : Fin 2, 0 ≤ w i := by
      intro i
      fin_cases i
      · simpa [w] using ha
      · exact hb
    have hsumw : Finset.univ.sum (fun i : Fin 2 ↦ w i) = 1 := by
      simpa only [w, Fin.sum_univ_two, ← Fin.succ_zero_eq_one' (n := 1),
        Fin.cases_zero, Fin.cases_succ] using hab
    have hjensen :=
      jensen_inequality_of_convexFunctionOn_univ (f := f) hfProper.1 hnotbot 2 w z hw hsumw
    simpa only [w, z, Fin.sum_univ_two, ← Fin.succ_zero_eq_one' (n := 1),
      Fin.cases_zero, Fin.cases_succ] using hjensen

/-- On the whole coordinate space, proper convexity agrees with explicit properness and
two-point Jensen convexity. -/
theorem properJensenConvex_iff {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    ProperJensenConvex f ↔ ProperConvexFunctionOn Set.univ f :=
  ⟨properConvexFunctionOn_univ_of_properJensenConvex f,
    properJensenConvex_of_properConvexFunctionOn_univ f⟩

end ERealFunction
