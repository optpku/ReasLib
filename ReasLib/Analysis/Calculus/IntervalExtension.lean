/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extending derivative partial sums from a closed interval

The fundamental theorem of calculus recovers function differences on a
closed interval from the continuous ordinary derivative. To extend a finite
partial sum, first extend its derivative sum by clamping the argument to the
interval, then integrate from a base point and add the original sum there.
If the derivatives are continuous on the interval, the result has a
continuous derivative on ℝ. Under the interval differentiability hypotheses,
it agrees with the original sum on the interval when the base point lies there.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F v : ℝ → E} {a b s t : ℝ}

/-- The primitive of a continuous velocity has the expected interval
derivative even at either endpoint and for either orientation. -/
theorem ContinuousOn.hasDerivWithinAt_intervalIntegral_Icc
    (hv : ContinuousOn v (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun y => ∫ r in s..y, v r) (v t) (Icc a b) t := by
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hm : StronglyMeasurableAtFilter v (𝓝[Icc a b] t) volume :=
    ⟨Icc a b, self_mem_nhdsWithin, hv.aestronglyMeasurable measurableSet_Icc⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hv.mono (uIcc_subset_Icc hs ht)).intervalIntegrable hm (hv t ht)

/-- Recover increments on any subinterval from a continuous right derivative
on the interior. No endpoint differentiability is needed. -/
theorem ContinuousOn.integral_eq_sub_of_hasDeriv_right_Icc
    (hf : ContinuousOn F (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivWithinAt F (v r) (Ioi r) r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ r in s..t, v r = F t - F s := by
  have hsub := uIcc_subset_Icc hs ht
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf.mono hsub)
    (fun r hr => hd r ⟨(le_min hs.1 ht.1).trans_lt hr.1, hr.2.trans_le (max_le hs.2 ht.2)⟩)
    (hv.mono hsub).intervalIntegrable

/-- A continuous right derivative extends to a derivative within the entire
closed interval. -/
theorem ContinuousOn.hasDerivWithinAt_Icc_of_hasDeriv_right
    (hf : ContinuousOn F (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivWithinAt F (v r) (Ioi r) r) (ht : t ∈ Icc a b) :
    HasDerivWithinAt F (v t) (Icc a b) t := by
  refine ((hv.hasDerivWithinAt_intervalIntegral_Icc ht ht).const_add (F t)).congr_of_mem ?_ ht
  intro y hy
  rw [hf.integral_eq_sub_of_hasDeriv_right_Icc hv hd ht hy, add_sub_cancel]

end

/-- The integral of the continuous ordinary derivative between two points of a closed interval equals the function difference, assuming differentiability on that interval. -/
theorem intervalIntegral.integral_deriv_eq_sub_of_differentiableOn_Icc
    {a b : ℝ} (F : ℝ → ℝ)
    (h_diff : DifferentiableOn ℝ F (Set.Icc a b))
    (h_diff_cont : ContinuousOn (deriv F) (Set.Icc a b))
    {x0 x : ℝ} (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ∫ t in x0..x, deriv F t = F x - F x0 := by
  apply h_diff.continuousOn.integral_eq_sub_of_hasDeriv_right_Icc h_diff_cont _ hx0 hx
  intro t ht
  exact (h_diff.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt.hasDerivWithinAt

/-- The extension of a successor-indexed partial sum obtained by integrating the interval extension of its derivative partial sum from a fixed basepoint. -/
noncomputable def derivPartialSumExtension
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (x0 : ℝ) (N : ℕ) : ℝ → ℝ :=
  fun x =>
    (Finset.range N).sum (fun n => f (n + 1) x0) +
      ∫ t in x0..x,
        Set.IccExtend ha
          (fun y : Set.Icc a b =>
            (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) t

/-- The extended partial sum takes its original partial-sum value at the basepoint. -/
@[simp] theorem derivPartialSumExtension_base {a b : ℝ} (ha : a ≤ b)
    (f : ℕ → ℝ → ℝ) (x0 : ℝ) (N : ℕ) :
    derivPartialSumExtension ha f x0 N x0 = (Finset.range N).sum (fun n => f (n + 1) x0) := by
  simp [derivPartialSumExtension]

/-- The derivative partial sum restricted to a closed interval is continuous when each summand is continuous there. -/
private lemma IntervalExtension.continuous_derivPartialSum_restrict
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (N : ℕ) :
    Continuous
      (fun y : Set.Icc a b =>
        (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) := by
  induction N with
  | zero =>
      simpa using (continuous_const : Continuous (fun _ : Set.Icc a b => (0 : ℝ)))
  | succ N ih =>
      have hterm : Continuous (fun y : Set.Icc a b => deriv (f (N + 1)) y) := by
        have hcont : ContinuousOn (fun x => deriv (f (N + 1)) x) (Set.Icc a b) := h_diff_cont N
        rw [continuousOn_iff_continuous_domRestrict] at hcont
        simpa using! hcont
      simpa [Finset.sum_range_succ] using! ih.add hterm

/-- The derivative of the extended partial sum is the interval extension of the derivative partial sum at every real point. -/
lemma hasDerivAt_derivPartialSumExtension
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt
      (derivPartialSumExtension ha f x0 N)
      (Set.IccExtend ha
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) x)
      x := by
  let gN : ℝ → ℝ :=
    Set.IccExtend ha
      (fun y : Set.Icc a b =>
        (Finset.range N).sum (fun n => deriv (f (n + 1)) y))
  have h_subtype_cont :
      Continuous
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) :=
    IntervalExtension.continuous_derivPartialSum_restrict f h_diff_cont N
  have h_gN_cont : Continuous gN :=
    (continuous_IccExtend_iff (a := a) (b := b) (h := ha)
      (f :=
        fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y))).2 h_subtype_cont
  have hint : IntervalIntegrable gN MeasureTheory.volume x0 x :=
    h_gN_cont.intervalIntegrable x0 x
  have hmeas : StronglyMeasurableAtFilter gN (nhds x) MeasureTheory.volume :=
    Continuous.stronglyMeasurableAtFilter h_gN_cont MeasureTheory.volume (nhds x)
  have hcontAt : ContinuousAt gN x := h_gN_cont.continuousAt
  have hderivInt : HasDerivAt (fun u => ∫ t in x0..u, gN t) (gN x) x :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hsum :
      HasDerivAt
        (fun u =>
          (Finset.range N).sum (fun n => f (n + 1) x0) +
            ∫ t in x0..u, gN t)
        (gN x) x :=
    (hderivInt.const_add ((Finset.range N).sum (fun n => f (n + 1) x0)))
  change HasDerivAt
    (fun u =>
      (Finset.range N).sum (fun n => f (n + 1) x0) +
        ∫ t in x0..u,
          Set.IccExtend ha
            (fun y : Set.Icc a b =>
              (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) t)
    (gN x) x
  simpa [gN] using hsum

/-- The ordinary derivative of the extended partial sum equals the interval extension of the derivative partial sum. -/
lemma deriv_derivPartialSumExtension
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) (x : ℝ) :
    deriv (derivPartialSumExtension ha f x0 N) x =
      Set.IccExtend ha
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) x :=
  (hasDerivAt_derivPartialSumExtension ha f h_diff_cont x0 N x).deriv

/-- On the closed interval, the derivative of the extended partial sum agrees with the derivative partial sum. -/
lemma deriv_derivPartialSumExtension_of_mem_Icc
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    deriv (derivPartialSumExtension ha f x0 N) x =
      (Finset.range N).sum (fun n => deriv (f (n + 1)) x) := by
  rw [deriv_derivPartialSumExtension ha f h_diff_cont x0 N x]
  simpa using
    (Set.IccExtend_of_mem (h := ha)
      (f :=
        fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) hx)

/-- The extended partial sum is differentiable on the whole real line. -/
lemma differentiable_derivPartialSumExtension
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) :
    Differentiable ℝ (derivPartialSumExtension ha f x0 N) := by
  intro x
  have hderivAt :
      HasDerivAt
        (derivPartialSumExtension ha f x0 N)
        (Set.IccExtend ha
          (fun y : Set.Icc a b =>
            (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) x)
        x :=
    hasDerivAt_derivPartialSumExtension ha f h_diff_cont x0 N x
  exact hderivAt.differentiableAt

/-- The derivative of the extended partial sum is continuous on the whole real line. -/
lemma continuous_deriv_derivPartialSumExtension
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) :
    Continuous (fun x => deriv (derivPartialSumExtension ha f x0 N) x) := by
  let gN : ℝ → ℝ :=
    Set.IccExtend ha
      (fun y : Set.Icc a b =>
        (Finset.range N).sum (fun n => deriv (f (n + 1)) y))
  have h_subtype_cont :
      Continuous
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) :=
    IntervalExtension.continuous_derivPartialSum_restrict f h_diff_cont N
  have h_gN_cont : Continuous gN :=
    (continuous_IccExtend_iff (a := a) (b := b) (h := ha)
      (f :=
        fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y))).2 h_subtype_cont
  have hderiv_eq :
      (fun x => deriv (derivPartialSumExtension ha f x0 N) x) = gN := by
    funext x
    simpa [gN] using deriv_derivPartialSumExtension ha f h_diff_cont x0 N x
  rw [hderiv_eq]
  exact h_gN_cont

/-- At points in the closed interval, the extended partial sum agrees with the original partial sum when its basepoint also lies in the interval. -/
lemma derivPartialSumExtension_eq_sum_of_mem_Icc
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n : ℕ, DifferentiableOn ℝ (f (n + 1)) (Set.Icc a b))
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    {x0 x : ℝ} (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (N : ℕ) :
    derivPartialSumExtension ha f x0 N x =
      (Finset.range N).sum (fun n => f (n + 1) x) := by
  have huIcc_subset : Set.uIcc x0 x ⊆ Set.Icc a b :=
    (Set.ordConnected_Icc).uIcc_subset hx0 hx
  have hInt_eq :
      ∫ t in x0..x,
        Set.IccExtend ha
          (fun y : Set.Icc a b =>
            (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) t =
      ∫ t in x0..x, (Finset.range N).sum (fun n => deriv (f (n + 1)) t) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    have htIcc : t ∈ Set.Icc a b := huIcc_subset ht
    simpa using
      (Set.IccExtend_of_mem (h := ha)
        (f :=
          fun y : Set.Icc a b =>
            (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) htIcc)
  have hInt_sum :
      ∫ t in x0..x, (Finset.range N).sum (fun n => deriv (f (n + 1)) t) =
        (Finset.range N).sum (fun n => (f (n + 1) x - f (n + 1) x0)) := by
    calc
      ∫ t in x0..x, (Finset.range N).sum (fun n => deriv (f (n + 1)) t)
          = (Finset.range N).sum (fun n => ∫ t in x0..x, deriv (f (n + 1)) t) := by
              refine intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
                (f := fun n t => (deriv (f (n + 1)) t : ℝ)) ?_
              intro n hn
              exact ((h_diff_cont n).mono huIcc_subset).intervalIntegrable
      _ = (Finset.range N).sum (fun n => (f (n + 1) x - f (n + 1) x0)) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            exact intervalIntegral.integral_deriv_eq_sub_of_differentiableOn_Icc
              (f (n + 1)) (h_diff n) (h_diff_cont n) hx0 hx
  have hsum_eq :
      (Finset.range N).sum (fun n => f (n + 1) x0) +
          (Finset.range N).sum (fun n => (f (n + 1) x - f (n + 1) x0)) =
        (Finset.range N).sum (fun n => f (n + 1) x) := by
    calc
      (Finset.range N).sum (fun n => f (n + 1) x0) +
          (Finset.range N).sum (fun n => (f (n + 1) x - f (n + 1) x0))
          = (Finset.range N).sum
              (fun n => f (n + 1) x0 + (f (n + 1) x - f (n + 1) x0)) := by
                rw [← Finset.sum_add_distrib]
      _ = (Finset.range N).sum (fun n => f (n + 1) x) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            ring
  calc
    derivPartialSumExtension ha f x0 N x
        = (Finset.range N).sum (fun n => f (n + 1) x0) +
            ∫ t in x0..x,
              Set.IccExtend ha
                (fun y : Set.Icc a b =>
                  (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) t := by
              rfl
    _ = (Finset.range N).sum (fun n => f (n + 1) x0) +
          ∫ t in x0..x, (Finset.range N).sum (fun n => deriv (f (n + 1)) t) := by
            rw [hInt_eq]
    _ = (Finset.range N).sum (fun n => f (n + 1) x0) +
          (Finset.range N).sum (fun n => (f (n + 1) x - f (n + 1) x0)) := by
            rw [hInt_sum]
    _ = (Finset.range N).sum (fun n => f (n + 1) x) := hsum_eq

