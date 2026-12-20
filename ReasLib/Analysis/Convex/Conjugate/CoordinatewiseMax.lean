/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Indicator
public import ReasLib.Analysis.Convex.SupportFunction.CoordinatewiseMax
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Tactic
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Fenchel conjugate of the coordinate maximum

On a nonempty finite coordinate space, the maximum of the coordinates has
Fenchel conjugate equal to the extended indicator of the standard simplex.
Simplex weights bound the dot product by the maximum. Off the simplex, a
negative weight or a sum of weights different from one makes the supremum
infinite.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
-/

@[expose] public section
open Matrix
open scoped BigOperators
noncomputable section

/-- The Fenchel conjugate of the coordinatewise maximum, expressed through the Euclidean pairing,
is the extended indicator of the standard simplex. -/
theorem conjugate_coordinatewiseMax_eq_extendedIndicator_stdSimplex {n : ℕ}
    [Nonempty (Fin n)] :
    (fun y : Fin n → ℝ ↦
      conjugate_function (fun x : Fin n → ℝ ↦ (coordinatewiseMax x : EReal))
        (dotProductEquiv ℝ (Fin n) y)) =
      extendedIndicator (standardSimplex ℝ (Fin n)) := by
  funext y
  by_cases hy : y ∈ standardSimplex ℝ (Fin n)
  · rw [extendedIndicator_of_mem hy, conjugate_function_apply]
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨x, rfl⟩
      have hdot : dotProduct y x ≤ coordinatewiseMax x := by
        -- Simplex weights form a convex combination of the coordinates of `x`.
        calc
          dotProduct y x = ∑ i, y i * x i := by
            simp [dotProduct]
          _ ≤ ∑ i, y i * coordinatewiseMax x := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (le_coordinatewiseMax x i) (hy.1 i)
          _ = (∑ i, y i) * coordinatewiseMax x := by
            rw [← Finset.sum_mul]
          _ = coordinatewiseMax x := by
            rw [hy.2, one_mul]
      have hdotE :
          (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) ≤ (coordinatewiseMax x : EReal) := by
        have hreal : ((dotProduct y x : ℝ) : EReal) ≤ (coordinatewiseMax x : EReal) := by
          exact_mod_cast hdot
        simpa [dotProductEquiv] using hreal
      change (((((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x : ℝ) : EReal) ≤ 0)
      have hsub : ((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x ≤ 0 := by
        simpa [dotProductEquiv] using sub_nonpos.mpr hdot
      exact_mod_cast hsub
    · refine le_sSup ?_
      refine ⟨0, ?_⟩
      simp [dotProductEquiv, coordinatewiseMax]
  · rw [extendedIndicator_of_not_mem hy, conjugate_function_apply]
    by_cases hsum : ∑ i, y i = 1
    · have hneg : ∃ j : Fin n, y j < 0 := by
        by_contra hnonneg
        apply hy
        refine ⟨?_, hsum⟩
        intro i
        exact le_of_not_gt (fun hi ↦ hnonneg ⟨i, hi⟩)
      rcases hneg with ⟨j, hyj⟩
      have hother : ∃ k : Fin n, k ≠ j := by
        by_contra hnot
        have huniq : ∀ k : Fin n, k = j := by
          intro k
          by_contra hkj
          exact hnot ⟨k, hkj⟩
        have huniv : (Finset.univ : Finset (Fin n)) = {j} := by
          ext b
          simp [huniq b]
        have hsum_single : ∑ i : Fin n, y i = y j := by
          rw [huniv]
          simp
        linarith [hyj, hsum, hsum_single]
      rcases hother with ⟨k, hkj⟩
      let gap : ℝ := -y j
      have hgap : 0 < gap := by
        simpa [gap] using neg_pos.mpr hyj
      refine (sSup_eq_top).2 ?_
      intro b hb
      rcases EReal.lt_iff_exists_real_btwn.1 hb with ⟨r, hbr, _⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (r / gap)
      have hr_lt : r < (m : ℝ) * gap := by
        have hm' : r / gap < (m : ℝ) := by
          exact_mod_cast hm
        exact (div_lt_iff₀ hgap).1 hm'
      let x : Fin n → ℝ := Pi.single j (-(m : ℝ))
      have hxmax : coordinatewiseMax x = 0 := by
        -- The selected coordinate is negative and the other witness coordinate stays at `0`.
        rw [coordinatewiseMax_eq_sup']
        apply le_antisymm
        · refine Finset.sup'_le Finset.univ_nonempty x ?_
          intro i hi
          by_cases hij : i = j
          · simp [x, hij]
          · simp [x, hij]
        · have hxk : x k = 0 := by simp [x, hkj]
          calc
            0 = x k := hxk.symm
            _ ≤ _ := Finset.le_sup' (s := Finset.univ) (f := x) (Finset.mem_univ k)
      have hvalue :
          (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - (coordinatewiseMax x : EReal) =
            (((m : ℝ) * gap : ℝ) : EReal) := by
        have hreal :
            ((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x = (m : ℝ) * gap := by
          rw [hxmax]
          have hdot :
              ((dotProductEquiv ℝ (Fin n) y) x : ℝ) = -(y j * (m : ℝ)) := by
            calc
              ((dotProductEquiv ℝ (Fin n) y) x : ℝ)
                  = dotProduct y x := by
                      simp [dotProductEquiv]
              _ = -(y j * (m : ℝ)) := by
                    rw [dotProduct]
                    rw [Finset.sum_eq_single j]
                    · simp [x]
                    · intro i hi hij
                      simp [x, hij]
                    · intro hj
                      exact (hj (Finset.mem_univ j)).elim
          rw [hdot]
          dsimp [gap]
          ring
        change (((((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x : ℝ) : EReal) =
            (((m : ℝ) * gap : ℝ) : EReal))
        exact_mod_cast hreal
      refine ⟨_, Set.mem_range.mpr ⟨x, rfl⟩, ?_⟩
      calc
        b < (r : EReal) := hbr
        _ < (((m : ℝ) * gap : ℝ) : EReal) := by
          exact_mod_cast hr_lt
        _ = (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - (coordinatewiseMax x : EReal) := by
          simpa using hvalue.symm
    · have hsum_lt_or_gt : ∑ i, y i < 1 ∨ 1 < ∑ i, y i := by
        exact lt_or_gt_of_ne hsum
      rcases hsum_lt_or_gt with hsum_lt | hsum_gt
      · let gap : ℝ := 1 - ∑ i, y i
        have hgap : 0 < gap := by
          dsimp [gap]
          linarith
        refine (sSup_eq_top).2 ?_
        intro b hb
        rcases EReal.lt_iff_exists_real_btwn.1 hb with ⟨r, hbr, _⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (r / gap)
        have hr_lt : r < (m : ℝ) * gap := by
          have hm' : r / gap < (m : ℝ) := by
            exact_mod_cast hm
          exact (div_lt_iff₀ hgap).1 hm'
        let x : Fin n → ℝ := fun _ ↦ -(m : ℝ)
        have hvalue :
            (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - (coordinatewiseMax x : EReal) =
              (((m : ℝ) * gap : ℝ) : EReal) := by
          have hreal :
              ((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x = (m : ℝ) * gap := by
            rw [dotProductEquiv_apply_const, coordinatewiseMax_const]
            dsimp [x, gap]
            ring
          change (((((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x : ℝ) : EReal) =
              (((m : ℝ) * gap : ℝ) : EReal))
          exact_mod_cast hreal
        refine ⟨_, Set.mem_range.mpr ⟨x, rfl⟩, ?_⟩
        calc
          b < (r : EReal) := hbr
          _ < (((m : ℝ) * gap : ℝ) : EReal) := by
            exact_mod_cast hr_lt
          _ = (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - (coordinatewiseMax x : EReal) := by
            simpa using hvalue.symm
      · let gap : ℝ := ∑ i, y i - 1
        have hgap : 0 < gap := by
          dsimp [gap]
          linarith
        refine (sSup_eq_top).2 ?_
        intro b hb
        rcases EReal.lt_iff_exists_real_btwn.1 hb with ⟨r, hbr, _⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (r / gap)
        have hr_lt : r < (m : ℝ) * gap := by
          have hm' : r / gap < (m : ℝ) := by
            exact_mod_cast hm
          exact (div_lt_iff₀ hgap).1 hm'
        let x : Fin n → ℝ := fun _ ↦ (m : ℝ)
        have hvalue :
            (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - (coordinatewiseMax x : EReal) =
              (((m : ℝ) * gap : ℝ) : EReal) := by
          have hreal :
              ((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x = (m : ℝ) * gap := by
            rw [dotProductEquiv_apply_const, coordinatewiseMax_const]
            dsimp [x, gap]
            ring
          change (((((dotProductEquiv ℝ (Fin n) y) x : ℝ) - coordinatewiseMax x : ℝ) : EReal) =
              (((m : ℝ) * gap : ℝ) : EReal))
          exact_mod_cast hreal
        refine ⟨_, Set.mem_range.mpr ⟨x, rfl⟩, ?_⟩
        calc
          b < (r : EReal) := hbr
          _ < (((m : ℝ) * gap : ℝ) : EReal) := by
            exact_mod_cast hr_lt
          _ = (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - (coordinatewiseMax x : EReal) := by
            simpa using hvalue.symm

-- Proof sketch: evaluate the function equality
-- `conjugate_coordinatewiseMax_eq_extendedIndicator_stdSimplex` at `y`.
/-- Evaluating the conjugacy equality at a vector gives the pointwise extended-indicator formula. -/
theorem conjugate_coordinatewiseMax_eq_extendedIndicator_stdSimplex_apply {n : ℕ}
    [Nonempty (Fin n)] (y : Fin n → ℝ) :
    conjugate_function (fun x : Fin n → ℝ ↦ (coordinatewiseMax x : EReal))
        (dotProductEquiv ℝ (Fin n) y) =
      extendedIndicator (standardSimplex ℝ (Fin n)) y := by
  simpa using
    congrArg (fun f : (Fin n → ℝ) → EReal ↦ f y)
      conjugate_coordinatewiseMax_eq_extendedIndicator_stdSimplex

-- Proof sketch: combine the pointwise conjugacy formula with the defining values of
-- `extendedIndicator` on and off the simplex.
section


open scoped Classical in
/-- The conjugate of the coordinatewise maximum is `0` on the standard simplex and `∞` outside it. -/
theorem conjugate_coordinatewiseMax_eq_if_mem_stdSimplex {n : ℕ} [Nonempty (Fin n)]
    (y : Fin n → ℝ) :
    conjugate_function (fun x : Fin n → ℝ ↦ (coordinatewiseMax x : EReal))
        (dotProductEquiv ℝ (Fin n) y) =
      if y ∈ standardSimplex ℝ (Fin n) then (0 : EReal) else ⊤ := by
  by_cases hy : y ∈ standardSimplex ℝ (Fin n)
  · simpa [hy] using
      conjugate_coordinatewiseMax_eq_extendedIndicator_stdSimplex_apply y
  · simpa [hy] using
      conjugate_coordinatewiseMax_eq_extendedIndicator_stdSimplex_apply y

end
end
