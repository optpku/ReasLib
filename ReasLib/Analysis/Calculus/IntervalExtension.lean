/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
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

/-- The integral of the continuous ordinary derivative between two points of a closed interval equals the function difference, assuming differentiability on that interval. -/
theorem intervalIntegral.integral_deriv_eq_sub_of_differentiableOn_Icc
    {a b : ℝ} (F : ℝ → ℝ)
    (h_diff : DifferentiableOn ℝ F (Set.Icc a b))
    (h_diff_cont : ContinuousOn (deriv F) (Set.Icc a b))
    {x0 x : ℝ} (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ∫ t in x0..x, deriv F t = F x - F x0 := by
  have huIcc_subset : Set.uIcc x0 x ⊆ Set.Icc a b :=
    (Set.ordConnected_Icc).uIcc_subset hx0 hx
  have hcont : ContinuousOn F (Set.uIcc x0 x) :=
    h_diff.continuousOn.mono huIcc_subset
  have hderiv :
      ∀ t ∈ Set.Ioo (min x0 x) (max x0 x),
        HasDerivWithinAt F (deriv F t) (Set.Ioi t) t := by
    intro t ht
    have htuIcc : t ∈ Set.uIcc x0 x := by
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have htIcc : t ∈ Set.Icc a b := huIcc_subset htuIcc
    have hamin : a ≤ min x0 x := le_min hx0.1 hx.1
    have hmaxb : max x0 x ≤ b := max_le hx0.2 hx.2
    have hta : a < t := by
      exact lt_of_le_of_lt hamin ht.1
    have htb : t < b := by
      exact lt_of_lt_of_le ht.2 hmaxb
    have hdiffWithin : DifferentiableWithinAt ℝ F (Set.Icc a b) t :=
      h_diff t htIcc
    have hIccNhds : Set.Icc a b ∈ nhds t := Icc_mem_nhds hta htb
    have hderivAt : HasDerivAt F (deriv F t) t :=
      (hdiffWithin.differentiableAt hIccNhds).hasDerivAt
    exact hderivAt.hasDerivWithinAt
  have hint : IntervalIntegrable (fun t => deriv F t) MeasureTheory.volume x0 x :=
    (h_diff_cont.mono huIcc_subset).intervalIntegrable
  have hIntegral : ∫ t in x0..x, deriv F t = F x - F x0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hint
  exact hIntegral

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

