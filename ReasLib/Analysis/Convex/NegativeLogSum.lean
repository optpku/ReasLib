/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.NegativeLog
public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Data.Real.Positive
public import ReasLib.Analysis.InnerProductSpace.StrongDual
public import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Order.PositiveOrthant
public import ReasLib.Analysis.Real.ExtendedSupInf
import Mathlib.Data.EReal.BigOperators

/-!
# Coordinatewise negative logarithm

The sum of the scalar negative-log barriers is finite exactly on the strictly
positive orthant. Under the dot-product pairing its Fenchel conjugate equals
`-n - ∑ i, log (-y i)` on the strictly negative orthant and `+∞` elsewhere.

On a finite Euclidean product the barrier is proper, lower semicontinuous,
and convex. For a positive threshold `α`, vectors with positive coordinates
and coordinate product at least `α` form its sublevel set at `-log α`.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 4 and 6.
-/

@[expose] public section

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The coordinatewise negative-log barrier on `Fin n → ℝ`, equal to the sum of the scalar
negative-log barriers over the coordinates. -/
def sum_negative_log_barrier (n : ℕ) : (Fin n → ℝ) → EReal :=
  fun x ↦ ∑ i, negative_log_barrier (x i)

/-- The finite sum of scalar negative-log barriers equals minus the sum of the logarithms
on the strictly positive orthant and equals `∞` elsewhere. -/
theorem sum_negative_log_barrier_apply (x : Fin n → ℝ) :
    sum_negative_log_barrier n x =
      if ∀ i : Fin n, 0 < x i then ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) else ⊤ := by
  classical
  by_cases hx : ∀ i : Fin n, 0 < x i
  · -- On the positive orthant, every summand is the finite value `-log (x i)`.
    rw [ite_eq_left hx]
    calc
      sum_negative_log_barrier n x
          = ∑ i : Fin n, ((-Real.log (x i) : ℝ) : EReal) := by
              simp [sum_negative_log_barrier, negative_log_barrier, hx]
      _ = (((∑ i : Fin n, -Real.log (x i) : ℝ)) : EReal) := by
            symm
            simpa using (ereal_coe_finset_sum Finset.univ (fun i : Fin n ↦ -Real.log (x i)))
      _ = ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) := by
            congr 1
            simp [Finset.sum_neg_distrib]
  · -- If one coordinate is nonpositive, its scalar barrier is `⊤`, so the whole sum is `⊤`.
    rw [ite_eq_right hx]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hrest_ne_bot :
        Finset.sum (Finset.univ.erase i) (fun j : Fin n ↦ negative_log_barrier (x j)) ≠ ⊥ := by
      -- Every remaining scalar barrier stays away from `⊥`.
      exact finset_sum_ne_bot_of_forall_neBot
        (fun (j : Fin n) (z : Fin n → ℝ) ↦ negative_log_barrier (z j))
        (Finset.univ.erase i) (fun j hj z ↦ by
          by_cases hj' : 0 < z j
          · simp [negative_log_barrier, hj']
          · simp [negative_log_barrier, hj']) x
    calc
      sum_negative_log_barrier n x
          = negative_log_barrier (x i) +
              Finset.sum (Finset.univ.erase i) (fun j : Fin n ↦ negative_log_barrier (x j)) := by
                rw [sum_negative_log_barrier]
                symm
                exact Finset.add_sum_erase Finset.univ
                  (fun j : Fin n ↦ negative_log_barrier (x j)) (Finset.mem_univ i)
      _ = ⊤ := by
            rw [show negative_log_barrier (x i) = ⊤ by simp [negative_log_barrier, hi]]
            exact EReal.top_add_of_ne_bot hrest_ne_bot

/-- On the positive orthant `positiveOrthant n`, the finite separable negative-log barrier is the
finite sum `-∑ i, log (x i)`. -/
@[simp] theorem sum_negative_log_barrier_of_mem_positiveOrthant
    {x : Fin n → ℝ} (hx : x ∈ positiveOrthant n) :
    sum_negative_log_barrier n x = ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) := by
  have hx' : ∀ i : Fin n, 0 < x i := (mem_positiveOrthant_iff n).mp hx
  rw [sum_negative_log_barrier_apply]
  simp [hx']

/-- Outside the positive orthant `positiveOrthant n`, the finite separable negative-log barrier is
`∞`. -/
@[simp] theorem sum_negative_log_barrier_of_not_mem_positiveOrthant
    {x : Fin n → ℝ} (hx : x ∉ positiveOrthant n) :
    sum_negative_log_barrier n x = (⊤ : EReal) := by
  have hx' : ¬ ∀ i : Fin n, 0 < x i :=
    fun h ↦ hx ((mem_positiveOrthant_iff n).mpr h)
  rw [sum_negative_log_barrier_apply]
  simp [hx']

/-- The sum of the scalar negative-log conjugate values equals minus the dimension minus
the sum of logarithms of the negated coordinates on the negative orthant, and `∞` elsewhere. -/
lemma sum_negative_log_barrier_scalar_conjugates (y : Fin n → ℝ) :
    (∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤) =
      if ∀ i : Fin n, y i < 0 then
        ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
      else ⊤ := by
  classical
  by_cases hy : ∀ i : Fin n, y i < 0
  · -- If every coordinate is negative, the scalar finite values sum inside `EReal`.
    rw [ite_eq_left hy]
    have hconst : (∑ _i : Fin n, (-1 : ℝ)) = -(n : ℝ) := by
      calc
        (∑ _i : Fin n, (-1 : ℝ)) = (Fintype.card (Fin n) : ℕ) • (-1 : ℝ) := by simp
        _ = -((Fintype.card (Fin n) : ℕ) : ℝ) := by
              rw [nsmul_eq_mul]
              ring
        _ = -(n : ℝ) := by simp
    have hreal :
        (∑ i : Fin n, (-1 - Real.log (-y i) : ℝ)) =
          (-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) := by
      -- Separate the constant `-1` contribution from the logarithmic sum.
      rw [Finset.sum_sub_distrib, hconst]
    calc
      (∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤)
          = ∑ i : Fin n, ((-1 - Real.log (-y i) : ℝ) : EReal) := by
              simp [hy]
      _ = (((∑ i : Fin n, (-1 - Real.log (-y i) : ℝ)) : ℝ) : EReal) := by
            symm
            simpa using
              (ereal_coe_finset_sum Finset.univ (fun i : Fin n ↦ -1 - Real.log (-y i)))
      _ = ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal) := by
            rw [hreal]
  · -- If one coordinate violates negativity, the corresponding scalar conjugate is `⊤`.
    rw [ite_eq_right hy]
    obtain ⟨i, hi⟩ := not_forall.mp hy
    have hrest_ne_bot :
        Finset.sum (Finset.univ.erase i)
            (fun j : Fin n ↦ if y j < 0 then ((-1 - Real.log (-y j) : ℝ) : EReal) else ⊤) ≠ ⊥ :=
      by
        -- Each scalar conjugate value is either a real coercion or `⊤`, so never `⊥`.
        exact finset_sum_ne_bot_of_forall_neBot
          (fun (j : Fin n) (z : Fin n → ℝ) ↦
            if z j < 0 then ((-1 - Real.log (-z j) : ℝ) : EReal) else ⊤)
          (Finset.univ.erase i) (fun j hj z ↦ by
            by_cases hj' : z j < 0
            · simpa [hj'] using (EReal.coe_ne_bot (-1 - Real.log (-z j) : ℝ))
            · simp [hj']) y
    calc
      (∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤)
          = (if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤) +
              Finset.sum (Finset.univ.erase i)
                (fun j : Fin n ↦ if y j < 0 then ((-1 - Real.log (-y j) : ℝ) : EReal) else ⊤) := by
                  symm
                  exact Finset.add_sum_erase Finset.univ
                    (fun j : Fin n ↦
                      if y j < 0 then ((-1 - Real.log (-y j) : ℝ) : EReal) else ⊤)
                    (Finset.mem_univ i)
      _ = ⊤ := by
            rw [show (if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤) = ⊤ by
                  simp [hi]]
            exact EReal.top_add_of_ne_bot hrest_ne_bot

/-- The algebraic-dual Fenchel conjugate of the coordinate negative-log barrier equals
`-n - ∑ i, log (-y i)` on the strictly negative orthant and equals `∞` elsewhere,
with the dual vector represented by the dot-product pairing. -/
theorem sum_negative_log_barrier_conjugate_eq
    (y : Fin n → ℝ) :
    conjugate_function (sum_negative_log_barrier n) (dotProductEquiv ℝ (Fin n) y) =
      if ∀ i : Fin n, y i < 0 then
        ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
      else ⊤ := by
  have hseparable :
      conjugate_function (sum_negative_log_barrier n)
          (LinearMap.lsum ℝ (fun _ : Fin n ↦ ℝ) ℝ
            (fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i))) =
        ∑ i : Fin n, conjugate_function negative_log_barrier
          (LinearMap.toSpanSingleton ℝ ℝ (y i)) := by
    -- Rewrite the barrier as a separable sum and apply conjugate decomposition.
    simpa [sum_negative_log_barrier] using!
      (conjugate_function_separable_sum_eq_sum_conjugate_function
        (f := fun _ : Fin n ↦ negative_log_barrier)
        (h_proper := fun _ ↦ isProperExtendedRealFunction_negative_log_barrier)
        (y := fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i)))
  -- Convert the Euclidean pairing dual into the product dual.
  rw [← lsum_toSpanSingleton_eq_dotProductEquiv y, hseparable]
  calc
    (∑ i : Fin n, conjugate_function negative_log_barrier
        (LinearMap.toSpanSingleton ℝ ℝ (y i)))
        = ∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤ := by
            -- Apply the scalar negative-log conjugate formula.
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [toSpanSingletonReal_eq_toDualMap]
            simpa [conjugate_function_primal_apply] using negative_log_barrier_conjugate_eq (y i)
    _ = if ∀ i : Fin n, y i < 0 then
          ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
        else ⊤ := sum_negative_log_barrier_scalar_conjugates y

section

variable {ι : Type*} [Fintype ι]

/-- The negative-log barrier on a finite Euclidean product is the separable sum of the
scalar negative-log barriers of its coordinates. -/
abbrev PiLp.negativeLogBarrier : EuclideanSpace ℝ ι → EReal :=
  PiLp.separableSum (fun _ : ι ↦ negative_log_barrier)

/-- The finite Euclidean negative-log barrier equals minus the sum of the coordinate
logarithms on the strictly positive orthant and equals `⊤` elsewhere. -/
theorem PiLp.negativeLogBarrier_apply (x : EuclideanSpace ℝ ι) :
    PiLp.negativeLogBarrier x =
      if ∀ i, 0 < x i then ((-∑ i, Real.log (x i) : ℝ) : EReal) else ⊤ := by
  classical
  unfold PiLp.negativeLogBarrier
  by_cases hx : ∀ i, 0 < x i
  · rw [ite_eq_left hx, PiLp.separableSum_apply]
    calc
      (∑ i, negative_log_barrier (x i)) =
          ∑ i, ((-Real.log (x i) : ℝ) : EReal) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact negative_log_barrier_of_pos (hx i)
      _ = (((∑ i, -Real.log (x i) : ℝ)) : EReal) := by
            symm
            simpa using
              (EReal.coe_finsetSum Finset.univ (fun i : ι ↦ -Real.log (x i)))
      _ = ((-∑ i, Real.log (x i) : ℝ) : EReal) := by
            congr 1
            simp [Finset.sum_neg_distrib]
  · rw [ite_eq_right hx, PiLp.separableSum_apply]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hrest_ne_bot :
        Finset.sum (Finset.univ.erase i) (fun j ↦ negative_log_barrier (x j)) ≠ ⊥ := by
      exact EReal.finset_sum_ne_bot (Finset.univ.erase i)
        (fun j ↦ negative_log_barrier (x j)) (fun j hj ↦ by
          by_cases hj' : 0 < x j
          · simp [negative_log_barrier, hj']
          · simp [negative_log_barrier, hj'])
    calc
      (∑ j, negative_log_barrier (x j)) =
          negative_log_barrier (x i) +
            Finset.sum (Finset.univ.erase i) (fun j ↦ negative_log_barrier (x j)) := by
              symm
              exact Finset.add_sum_erase (s := Finset.univ) (a := i)
                (fun j ↦ negative_log_barrier (x j)) (Finset.mem_univ i)
      _ = ⊤ := by
            rw [negative_log_barrier_of_nonpos (le_of_not_gt hi)]
            exact EReal.top_add_of_ne_bot hrest_ne_bot

/-- The positive-product superlevel set at a real threshold `α` consists of vectors
with strictly positive coordinates whose product is at least `α`. -/
def positiveProductSuperlevelSet (α : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 < x i) ∧ α ≤ ∏ i, x i}

/-- A vector belongs to `positiveProductSuperlevelSet α` exactly when all of its coordinates are
positive and its coordinate product is at least `α`. -/
@[simp]
theorem mem_positiveProductSuperlevelSet_iff (α : ℝ) (x : EuclideanSpace ℝ ι) :
    x ∈ positiveProductSuperlevelSet α ↔
      (∀ i, 0 < x i) ∧ α ≤ ∏ i, x i :=
  Iff.rfl

/-- The effective domain of the separable-sum negative-log barrier is
exactly the positive orthant. -/
theorem mem_effective_domain_separableSum_negative_log_barrier_iff (x : EuclideanSpace ℝ ι) :
    x ∈ effective_domain PiLp.negativeLogBarrier ↔ ∀ i, 0 < x i := by
  -- The finite separable barrier is finite exactly when every coordinate stays on the positive
  -- ray.
  have hsum :
      PiLp.negativeLogBarrier x =
        if ∀ i, 0 < x i then ((-∑ i, Real.log (x i) : ℝ) : EReal) else ⊤ := by
    exact PiLp.negativeLogBarrier_apply x
  rw [mem_effective_domain, hsum]
  by_cases hx : ∀ i, 0 < x i
  · simpa [hx] using (EReal.coe_lt_top (-∑ i, Real.log (x i)))
  · simp [hx]

/-- The separable-sum negative-log barrier is proper, lower
semicontinuous, and convex. -/
lemma separableSum_negative_log_barrier_proper_closed_convex :
    IsProperExtendedRealFunction (PiLp.negativeLogBarrier (ι := ι)) ∧
      LowerSemicontinuous (PiLp.negativeLogBarrier (ι := ι)) ∧
      is_convex_function (PiLp.negativeLogBarrier (ι := ι)) := by
  have hne_bot_all : ∀ x : EuclideanSpace ℝ ι, PiLp.negativeLogBarrier x ≠ ⊥ := by
    intro x
    -- The barrier either evaluates to a real number or to `⊤`, never to `⊥`.
    have hsum :
        PiLp.negativeLogBarrier x =
          if ∀ i, 0 < x i then ((-∑ i, Real.log (x i) : ℝ) : EReal) else ⊤ := by
      exact PiLp.negativeLogBarrier_apply x
    rw [hsum]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  refine ⟨?_, ?_, ?_⟩
  · -- Properness comes from the absence of `⊥` and the finite value at the all-ones point.
    refine ⟨hne_bot_all, ?_⟩
    refine ⟨WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)), ?_⟩
    rw [mem_effective_domain_separableSum_negative_log_barrier_iff]
    intro i
    simp
  · -- Each strict superlevel set is open by a product inequality on the positive parts.
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    by_cases hy_top : y = ⊤
    · simp [hy_top]
    · by_cases hy_bot : y = ⊥
      · have hpreimage : (PiLp.negativeLogBarrier (ι := ι)) ⁻¹' Set.Ioi y = Set.univ := by
          ext x
          constructor
          · intro hx
            simp
          · intro hx
            simpa [hy_bot] using (bot_lt_iff_ne_bot.mpr (hne_bot_all x))
        simp [hpreimage]
      · have hy_coe : (((y.toReal : ℝ)) : EReal) = y := EReal.coe_toReal hy_top hy_bot
        rw [← hy_coe]
        let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∏ i, max (x i) 0
        have hg : Continuous g := by
          unfold g
          refine continuous_finsetProd Finset.univ ?_
          intro i hi
          exact (PiLp.continuous_apply (2 : ENNReal) (fun _ : ι ↦ ℝ) i).max continuous_const
        have hpreimage :
            PiLp.negativeLogBarrier ⁻¹' Set.Ioi (((y.toReal : ℝ)) : EReal) =
              g ⁻¹' Set.Iio (Real.exp (-y.toReal)) := by
          ext x
          constructor
          · intro hx
            by_cases hxpos : ∀ i, 0 < x i
            · have hprod_pos : 0 < ∏ i, x i := by
                exact Finset.prod_pos fun i hi ↦ hxpos i
              have hreal : y.toReal < -∑ i, Real.log (x i) := by
                have hsum :
                    PiLp.negativeLogBarrier x = (((-∑ i, Real.log (x i) : ℝ)) : EReal) := by
                  simpa [hxpos] using PiLp.negativeLogBarrier_apply x
                rw [Set.mem_preimage, hsum] at hx
                have hx' :
                    (((y.toReal : ℝ)) : EReal) <
                      (((-∑ i, Real.log (x i) : ℝ)) : EReal) := hx
                exact_mod_cast hx'
              have hlog : Real.log (∏ i, x i) < -y.toReal := by
                rw [Real.log_prod]
                · linarith
                · intro i hi
                  exact (hxpos i).ne'
              have hprod_lt : ∏ i, x i < Real.exp (-y.toReal) :=
                (Real.log_lt_iff_lt_exp hprod_pos).1 hlog
              have hg_eq : g x = ∏ i, x i := by
                unfold g
                refine Finset.prod_congr rfl ?_
                intro i hi
                exact max_eq_left (le_of_lt (hxpos i))
              simpa [Set.mem_preimage, hg_eq] using hprod_lt
            · obtain ⟨i, hi⟩ := not_forall.mp hxpos
              have hprod_zero : g x = 0 := by
                unfold g
                rw [Finset.prod_eq_zero_iff]
                exact ⟨i, Finset.mem_univ i, by simp [le_of_not_gt hi]⟩
              have hxg : g x < Real.exp (-y.toReal) := by
                simpa [hprod_zero] using Real.exp_pos (-y.toReal)
              simpa [Set.mem_preimage] using hxg
          · intro hx
            by_cases hxpos : ∀ i, 0 < x i
            · have hprod_pos : 0 < ∏ i, x i := by
                exact Finset.prod_pos fun i hi ↦ hxpos i
              have hprod_lt : ∏ i, x i < Real.exp (-y.toReal) := by
                have hg_eq : g x = ∏ i, x i := by
                  unfold g
                  refine Finset.prod_congr rfl ?_
                  intro i hi
                  exact max_eq_left (le_of_lt (hxpos i))
                simpa [Set.mem_preimage, hg_eq] using hx
              have hlog : Real.log (∏ i, x i) < -y.toReal :=
                (Real.log_lt_iff_lt_exp hprod_pos).2 hprod_lt
              have hreal : y.toReal < -∑ i, Real.log (x i) := by
                rw [Real.log_prod] at hlog
                · linarith
                · intro i hi
                  exact (hxpos i).ne'
              have hx' :
                  (((y.toReal : ℝ)) : EReal) <
                    (((-∑ i, Real.log (x i) : ℝ)) : EReal) := by
                exact_mod_cast hreal
              have hsum :
                  PiLp.negativeLogBarrier x = (((-∑ i, Real.log (x i) : ℝ)) : EReal) := by
                  simpa [hxpos] using PiLp.negativeLogBarrier_apply x
              rw [Set.mem_preimage, hsum]
              exact hx'
            · have hx' : (((y.toReal : ℝ)) : EReal) < (⊤ : EReal) := by
                simp
              have hsum : PiLp.negativeLogBarrier x = (⊤ : EReal) := by
                simpa [hxpos] using PiLp.negativeLogBarrier_apply x
              rw [Set.mem_preimage, hsum]
              exact hx'
        simpa [hpreimage] using! isOpen_lt hg continuous_const
  · have hne_bot :
        ∀ x : EuclideanSpace ℝ ι,
          x ∈ effective_domain PiLp.negativeLogBarrier → PiLp.negativeLogBarrier x ≠ ⊥ := by
        intro x hx
        exact hne_bot_all x
    rw [is_convex_function_iff_convexOn_toReal hne_bot]
    have hneglog_convex : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) := by
      exact
        ((strictConcaveOn_log_Ioi.concaveOn).neg :
          ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t))
    refine ⟨?_, ?_⟩
    · -- Positivity of each coordinate is preserved under convex combinations.
      intro x hx y hy a b ha hb hab
      rw [mem_effective_domain_separableSum_negative_log_barrier_iff] at hx hy ⊢
      intro i
      have hcomb : (a • x + b • y) i = a * x i + b * y i := by
        simp [smul_eq_mul]
      rw [hcomb]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, zero_mul, hb1, one_mul]
        simpa using hy i
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hax : 0 < a * x i := mul_pos hapos (hx i)
        have hby : 0 ≤ b * y i := mul_nonneg hb (hy i).le
        nlinarith
    · intro x hx y hy a b ha hb hab
      have hxpos := (mem_effective_domain_separableSum_negative_log_barrier_iff x).1 hx
      have hypos := (mem_effective_domain_separableSum_negative_log_barrier_iff y).1 hy
      have hcomb_pos : ∀ i, 0 < (a • x + b • y) i := by
        intro i
        have hcomb : (a • x + b • y) i = a * x i + b * y i := by
          simp [smul_eq_mul]
        rw [hcomb]
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          rw [ha0, zero_mul, hb1, one_mul]
          simpa using hypos i
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hax : 0 < a * x i := mul_pos hapos (hxpos i)
          have hby : 0 ≤ b * y i := mul_nonneg hb (hypos i).le
          nlinarith
      have hcoord :
          ∀ i,
            -Real.log ((a • x + b • y) i) ≤
              a * (-Real.log (x i)) + b * (-Real.log (y i)) := by
        intro i
        have hineq :=
          hneglog_convex.2 (show x i ∈ Set.Ioi (0 : ℝ) by exact hxpos i)
            (show y i ∈ Set.Ioi (0 : ℝ) by exact hypos i) ha hb hab
        simpa [smul_eq_mul] using hineq
      have hsum :
          ∑ i, -Real.log ((a • x + b • y) i) ≤
            ∑ i, (a * (-Real.log (x i)) + b * (-Real.log (y i))) := by
        exact Finset.sum_le_sum fun i hi ↦ hcoord i
      have hx_toReal : (PiLp.negativeLogBarrier x).toReal = ∑ i, -Real.log (x i) := by
        have hsum : PiLp.negativeLogBarrier x = (((-∑ i, Real.log (x i) : ℝ)) : EReal) := by
          simpa [hxpos] using PiLp.negativeLogBarrier_apply x
        rw [hsum]
        rw [EReal.toReal_coe, Finset.sum_neg_distrib]
      have hy_toReal : (PiLp.negativeLogBarrier y).toReal = ∑ i, -Real.log (y i) := by
        have hsum : PiLp.negativeLogBarrier y = (((-∑ i, Real.log (y i) : ℝ)) : EReal) := by
          simpa [hypos] using PiLp.negativeLogBarrier_apply y
        rw [hsum]
        rw [EReal.toReal_coe, Finset.sum_neg_distrib]
      have hcomb_toReal : (PiLp.negativeLogBarrier (a • x + b • y)).toReal = ∑ i, -Real.log ((a • x + b • y) i) := by
        have hsum :
            PiLp.negativeLogBarrier (a • x + b • y) =
              if ∀ i, 0 < (a • x + b • y) i then
                (((-∑ i, Real.log ((a • x + b • y) i) : ℝ)) : EReal)
              else ⊤ := by
          exact PiLp.negativeLogBarrier_apply (a • x + b • y)
        rw [hsum]
        rw [ite_eq_left hcomb_pos]
        rw [EReal.toReal_coe, Finset.sum_neg_distrib]
      calc
        (PiLp.negativeLogBarrier (a • x + b • y)).toReal = ∑ i, -Real.log ((a • x + b • y) i) := hcomb_toReal
        _ ≤ ∑ i, (a * (-Real.log (x i)) + b * (-Real.log (y i))) := hsum
        _ = a * ∑ i, -Real.log (x i) + b * ∑ i, -Real.log (y i) := by
          calc
            ∑ i, (a * (-Real.log (x i)) + b * (-Real.log (y i))) =
                ∑ i, a * (-Real.log (x i)) + ∑ i, b * (-Real.log (y i)) := by
                  rw [Finset.sum_add_distrib]
            _ = a * ∑ i, -Real.log (x i) + b * ∑ i, -Real.log (y i) := by
                  simp_rw [Finset.mul_sum]
        _ = a * (PiLp.negativeLogBarrier x).toReal + b * (PiLp.negativeLogBarrier y).toReal := by
          rw [hx_toReal, hy_toReal]

-- Proof sketch: unfold `positiveProductSuperlevelSet` and
-- `PiLp.negativeLogBarrier_apply`. On the positive orthant, the inequality
-- `-∑ j log (x j) ≤ -log α` is equivalent to `α ≤ ∏ j, x j` by logarithm identities, while
-- outside the positive orthant the barrier value is `⊤`, so the sublevel condition fails.
/-- The positive-product superlevel set is the `(-log α)`-sublevel set of the canonical
separable-sum negative-log barrier. -/
theorem positiveProductSuperlevelSet_eq_sublevelSet
    (α : PosReal) :
    positiveProductSuperlevelSet (ι := ι) (α : ℝ) =
      PiLp.negativeLogBarrier ⁻¹' Set.Iic ((-Real.log (α : ℝ) : ℝ) : EReal) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxpos, hαx⟩
    -- On the positive orthant, the barrier inequality is equivalent to the product constraint.
    have hsum : PiLp.negativeLogBarrier x = (((-∑ i, Real.log (x i) : ℝ)) : EReal) := by
      simpa [hxpos] using PiLp.negativeLogBarrier_apply x
    have hlog_le : Real.log (α : ℝ) ≤ ∑ i, Real.log (x i) := by
      have hxprod_pos : 0 < ∏ i, x i := by
        exact Finset.prod_pos fun i hi ↦ hxpos i
      have hαlog : Real.log (α : ℝ) ≤ Real.log (∏ i, x i) :=
        Real.log_le_log α.2 hαx
      rwa [Real.log_prod (fun i hi ↦ (hxpos i).ne')] at hαlog
    have hreal : (-∑ i, Real.log (x i) : ℝ) ≤ -Real.log (α : ℝ) := by
      linarith
    rw [Set.mem_preimage, Set.mem_Iic, hsum]
    exact_mod_cast hreal
  · intro hx
    by_cases hxpos : ∀ i, 0 < x i
    · -- Once the barrier value is finite, exponentiating the log inequality recovers the product
      -- lower bound.
      have hsum : PiLp.negativeLogBarrier x = (((-∑ i, Real.log (x i) : ℝ)) : EReal) := by
        simpa [hxpos] using PiLp.negativeLogBarrier_apply x
      have hreal : (-∑ i, Real.log (x i) : ℝ) ≤ -Real.log (α : ℝ) := by
        have hx' : PiLp.negativeLogBarrier x ≤ (((-Real.log (α : ℝ) : ℝ)) : EReal) := by
          simpa [Set.mem_preimage, Set.mem_Iic] using hx
        rw [hsum] at hx'
        exact_mod_cast hx'
      have hlog : Real.log (α : ℝ) ≤ ∑ i, Real.log (x i) := by
        linarith
      have hαx : (α : ℝ) ≤ ∏ i, x i := by
        calc
          (α : ℝ) = Real.exp (Real.log (α : ℝ)) := by
            rw [Real.exp_log α.2]
          _ ≤ Real.exp (∑ i, Real.log (x i)) := by
            exact Real.exp_le_exp.mpr hlog
          _ = ∏ i, x i := by
            rw [Real.exp_sum]
            refine Finset.prod_congr rfl ?_
            intro i hi
            rw [Real.exp_log (hxpos i)]
      exact ⟨hxpos, hαx⟩
    · -- Outside the positive orthant, the separable barrier is `⊤`, so the sublevel condition
      -- cannot hold.
      have hsum : PiLp.negativeLogBarrier x = (⊤ : EReal) := by
        simpa [hxpos] using PiLp.negativeLogBarrier_apply x
      have hx' : ¬ x ∈ PiLp.negativeLogBarrier ⁻¹' Set.Iic (((-Real.log (α : ℝ) : ℝ)) : EReal) := by
        rw [Set.mem_preimage, Set.mem_Iic, hsum]
        simp
      exact False.elim (hx' hx)

end

end
