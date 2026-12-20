/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Kurdyka–Łojasiewicz desingularizing functions

A desingularizer is concave, vanishes at zero, and is continuously
differentiable with positive derivative on the positive part of its window.
This module treats finite windows and windows with an extended-real upper
endpoint. It constructs linear and power desingularizers, including the
power associated with a lower growth bound.

Admissible functions can be restricted to smaller windows or added over a
nonempty finite family on a common real window. Strict monotonicity gives
a limit transfer from desingularized gaps to gaps, and concavity bounds
the drop between two gaps by the tangent at the larger gap.
-/

public section
open Set
/-- A KL desingularizing function on a real interval. Positivity of the radius is
an assumption on the KL neighborhood, rather than part of this predicate. -/
@[expose] def IsKLDesingularizer (φ : ℝ → ℝ) (η : ℝ) : Prop :=
  ConcaveOn ℝ (Ico 0 η) φ ∧ φ 0 = 0 ∧ ContDiffOn ℝ 1 φ (Ioo 0 η) ∧
    ContinuousAt φ 0 ∧ ∀ t ∈ Ioo 0 η, 0 < deriv φ t
/-- Desingularizers are strictly positive at positive arguments in their interval. -/
theorem IsKLDesingularizer.pos {φ : ℝ → ℝ} {η t : ℝ}
    (h : IsKLDesingularizer φ η) (ht : t ∈ Ioo 0 η) : 0 < φ t := by
  have hc : ContinuousOn φ (Icc 0 t) := by
    intro y hy
    by_cases hy0 : y = 0
    · simpa only [hy0] using h.2.2.2.1.continuousWithinAt
    · have hmem : y ∈ Ioo 0 η := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0),hy.2.trans_lt ht.2⟩
      exact (h.2.2.1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)).continuousWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) t) hc
    (fun y hy => h.2.2.2.2 y (by rw [interior_Icc] at hy; exact ⟨hy.1,hy.2.trans ht.2⟩))
  simpa only [h.2.1] using hm (by simp [ht.1.le]) (by simp [ht.1.le]) ht.1
/-- A positive linear function is a desingularizer for any radius. -/
theorem IsKLDesingularizer.linear {a : ℝ} (ha : 0 < a) (η : ℝ) :
    IsKLDesingularizer (fun t => a*t) η := by
  refine ⟨?_,by simp,?_,?_,?_⟩
  · refine ⟨convex_Ico _ _,?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    nlinarith
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · exact continuous_const.continuousAt.mul continuous_id.continuousAt
  · intro t ht
    simpa only [deriv_const_mul_id] using ha

/-- Positive multiples of powers with exponent in `(0,1]` are KL desingularizers.
Only the positive interval is differentiated; continuity at zero follows from
the strictly positive exponent. -/
theorem IsKLDesingularizer.rpow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq1 : q ≤ 1)
    (η : ℝ) : IsKLDesingularizer (fun t : ℝ => a*t^q) η := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ((Real.concaveOn_rpow hq.le hq1).smul ha.le).subset
      (fun _ ht => ht.1) (convex_Ico _ _)
  · simp [Real.zero_rpow hq.ne']
  · intro t ht
    exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne ht.1.ne')).contDiffWithinAt
  · exact continuous_const.continuousAt.mul
      (continuousAt_id.rpow_const (Or.inr hq.le))
  · intro t ht
    rw [deriv_const_mul _ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).differentiableAt,
      Real.deriv_rpow_const]
    exact mul_pos ha (mul_pos hq (Real.rpow_pos_of_pos ht.1 _))

/-- A finite-window desingularizer is nonnegative, continuous, and concave on `Set.Ico 0 η`,
vanishes at zero, and is continuously differentiable with positive derivative on `Set.Ioo 0 η`. -/
@[expose] def IsFiniteKLDesingularizer (η : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < η ∧ Set.MapsTo φ (Set.Ico 0 η) (Set.Ici 0) ∧
    ConcaveOn ℝ (Set.Ico 0 η) φ ∧ ContinuousOn φ (Set.Ico 0 η) ∧ φ 0 = 0 ∧
    ContDiffOn ℝ 1 φ (Set.Ioo 0 η) ∧ ∀ s ∈ Set.Ioo 0 η, 0 < deriv φ s

/-- The interval, range, and regularity conditions for a finite-window desingularizer. -/
theorem isFiniteKLDesingularizer_iff {η : ℝ} {φ : ℝ → ℝ} :
    IsFiniteKLDesingularizer η φ ↔
      0 < η ∧ Set.MapsTo φ (Set.Ico 0 η) (Set.Ici 0) ∧
        ConcaveOn ℝ (Set.Ico 0 η) φ ∧ ContinuousOn φ (Set.Ico 0 η) ∧ φ 0 = 0 ∧
        ContDiffOn ℝ 1 φ (Set.Ioo 0 η) ∧ ∀ s ∈ Set.Ioo 0 η, 0 < deriv φ s := by
  -- The definition already lists the conditions in this order.
  rfl

/-- The desingularizer associated with a power growth bound of coefficient `c` and exponent `r`. -/
@[expose] noncomputable def klPowerDesingularizer (c r : ℝ) : ℝ → ℝ :=
  fun s ↦ r * Real.rpow c (-(1 / r)) * Real.rpow s (1 / r)

/-- Evaluation of the power desingularizer in terms of the growth coefficient and exponent. -/
theorem klPowerDesingularizer_apply (c r s : ℝ) :
    klPowerDesingularizer c r s = r * Real.rpow c (-(1 / r)) * Real.rpow s (1 / r) := by
  -- Apply the defining function to `s`.
  rfl

/-- For positive `c`, `r`, and value gap `s`, the derivative of the power
desingularizer is the inverse growth scale `(s / c) ^ (1 / r)` divided by `s`. -/
theorem deriv_klPowerDesingularizer {c r s : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hs : 0 < s) : deriv (klPowerDesingularizer c r) s = Real.rpow (s / c) (1 / r) / s := by
  -- Differentiate the power, then cancel the exponent against the leading factor `r`.
  unfold klPowerDesingularizer
  simp only [Real.rpow_eq_pow, deriv_const_mul_field, Real.deriv_rpow_const]
  have hcancel : r * (1 / r) = 1 := mul_one_div_cancel hr.ne'
  calc
    _ = (r * (1 / r)) * (c ^ (-(1 / r)) * s ^ (1 / r - 1)) := by ring
    _ = Real.rpow (s / c) (1 / r) / s := by
      rw [hcancel, one_mul, Real.rpow_sub_one hs.ne', Real.rpow_neg hc.le, Real.rpow_eq_pow,
        Real.div_rpow hs.le hc.le]
      simp only [div_eq_mul_inv]
      ring

/-- The power desingularizer has positive derivative at every
positive gap. -/
private lemma deriv_klPowerDesingularizer_pos {c r s : ℝ} (hc : 0 < c) (hr : 0 < r) (hs : 0 < s) :
    0 < deriv (klPowerDesingularizer c r) s := by
  -- Both the inverse growth scale and the gap are positive.
  rw [deriv_klPowerDesingularizer hc hr hs]
  exact div_pos (Real.rpow_pos_of_pos (div_pos hs hc) _) hs

/-- For a positive growth coefficient and exponent `r ≥ 1`, the power desingularizer
is admissible on every positive finite window. -/
theorem isFiniteKLDesingularizer_klPowerDesingularizer {η c r : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hr : 1 ≤ r) : IsFiniteKLDesingularizer η (klPowerDesingularizer c r) := by
  -- The reciprocal exponent gives concavity; the positive scale preserves it.
  have hrPos : 0 < r := zero_lt_one.trans_le hr
  have hq : 0 < 1 / r := one_div_pos.mpr hrPos
  have hqLe : 1 / r ≤ 1 := (div_le_iff₀ hrPos).mpr (by rwa [one_mul])
  have hscale : 0 ≤ r * c ^ (-(1 / r)) := mul_nonneg hrPos.le (Real.rpow_nonneg hc.le _)
  refine ⟨hη, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact mul_nonneg hscale (Real.rpow_nonneg hs.1 _)
  · exact ((Real.concaveOn_rpow hq.le hqLe).subset
      Set.Ico_subset_Ici_self (convex_Ico _ _)).smul hscale
  · exact (continuous_const.mul (Real.continuous_rpow_const hq.le)).continuousOn
  · simp only [klPowerDesingularizer, Real.rpow_eq_pow, Real.zero_rpow hq.ne', mul_zero]
  -- Away from zero the power is smooth, and the derivative formula gives its sign.
  · intro s hs
    have hpow : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ (1 / r)) s :=
      Real.contDiffAt_rpow_const_of_ne hs.1.ne'
    exact (hpow.const_smul (r * c ^ (-(1 / r)))).contDiffWithinAt
  · exact fun s hs ↦ deriv_klPowerDesingularizer_pos hc hrPos hs.1

namespace KurdykaLojasiewicz

open Filter
open scoped BigOperators Topology

/-- A Kurdyka--Łojasiewicz desingularizer on `[0, η)` is nonnegative,
continuous at zero, `C¹` on `(0, η)`, concave, normalized at zero, and has
positive derivative on `(0, η)`. -/
@[expose] def IsDesingularizer (η : ℝ) (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ico 0 η) (Ici 0) ∧
    ContinuousWithinAt φ (Ico 0 η) 0 ∧
    φ 0 = 0 ∧
    ContDiffOn ℝ 1 φ (Ioo 0 η) ∧
    (∀ s ∈ Ioo 0 η, 0 < deriv φ s) ∧
    ConcaveOn ℝ (Ico 0 η) φ

/-- The defining conditions of a Kurdyka--Łojasiewicz desingularizer. -/
theorem isDesingularizer_iff (η : ℝ) (φ : ℝ → ℝ) :
    IsDesingularizer η φ ↔
      MapsTo φ (Ico 0 η) (Ici 0) ∧
        ContinuousWithinAt φ (Ico 0 η) 0 ∧
        φ 0 = 0 ∧
        ContDiffOn ℝ 1 φ (Ioo 0 η) ∧
        (∀ s ∈ Ioo 0 η, 0 < deriv φ s) ∧
        ConcaveOn ℝ (Ico 0 η) φ := Iff.rfl

/-- Admissibility of a desingularizing function on the half-open level window
with upper endpoint `η`, which may be infinite. -/
@[expose] def IsDesingularizingOn (η : EReal) (φ : ℝ → ℝ) : Prop :=
  let window := {s : ℝ | 0 ≤ s ∧ (s : EReal) < η}
  let positiveWindow := {s : ℝ | 0 < s ∧ (s : EReal) < η}
  φ 0 = 0 ∧ (∀ s ∈ window, 0 ≤ φ s) ∧ ContinuousOn φ window ∧ ConcaveOn ℝ window φ ∧
    ContDiffOn ℝ 1 φ positiveWindow ∧ ∀ s ∈ positiveWindow, 0 < deriv φ s

/-- At a real cutoff `r`, the admissibility windows are `Set.Ico 0 r` and `Set.Ioo 0 r`. -/
theorem isDesingularizingOn_coe_iff {r : ℝ} {φ : ℝ → ℝ} :
    IsDesingularizingOn (r : EReal) φ ↔
      φ 0 = 0 ∧ (∀ s ∈ Set.Ico 0 r, 0 ≤ φ s) ∧ ContinuousOn φ (Set.Ico 0 r) ∧
        ConcaveOn ℝ (Set.Ico 0 r) φ ∧ ContDiffOn ℝ 1 φ (Set.Ioo 0 r) ∧
          ∀ s ∈ Set.Ioo 0 r, 0 < deriv φ s := by
  -- Both upper bounds compare real values, so the casts can be removed.
  simp only [IsDesingularizingOn, EReal.coe_lt_coe_iff, Set.Ico, Set.Ioo]

/-- The set of admissible Kurdyka–Łojasiewicz desingularizers for a positive
extended-real cutoff `η`, including `η = ⊤`. -/
@[expose] def desingularizers (η : EReal) (_hη : 0 < η) : Set (ℝ → ℝ) :=
  {φ | IsDesingularizingOn η φ}

/-- For a positive extended-real cutoff `η`, membership in the desingularizer
family is equivalent to admissibility on the level window with endpoint `η`. -/
theorem mem_desingularizers_iff {η : EReal} (hη : 0 < η) {φ : ℝ → ℝ} :
    φ ∈ desingularizers η hη ↔ IsDesingularizingOn η φ :=
  Iff.rfl

/-- An admissible desingularizer has positive derivative on the strict level window. -/
theorem IsDesingularizingOn.deriv_pos {η : EReal} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) {s : ℝ} (hs : 0 < s) (hsη : (s : EReal) < η) :
    0 < deriv φ s := by
  -- The strict window bounds give the input to the derivative-positivity condition.
  unfold IsDesingularizingOn at hφ
  exact hφ.2.2.2.2.2 s ⟨hs, hsη⟩

/-- A desingularizer admissible at `η` remains admissible at any real cutoff `r ≤ η`. -/
theorem IsDesingularizingOn.restrictReal {η : EReal} {r : ℝ} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) (hr : (r : EReal) ≤ η) :
    IsDesingularizingOn (r : EReal) φ := by
  -- The smaller intervals lie in the original windows, and the half-open interval is convex.
  obtain ⟨hZero, hNonneg, hCont, hConcave, hSmooth, hPos⟩ := hφ
  have hHalf : Set.Ico 0 r ⊆ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} :=
    fun _ hs ↦ ⟨hs.1, (EReal.coe_lt_coe_iff.mpr hs.2).trans_le hr⟩
  have hOpen : Set.Ioo 0 r ⊆ {s : ℝ | 0 < s ∧ (s : EReal) < η} :=
    fun _ hs ↦ ⟨hs.1, (EReal.coe_lt_coe_iff.mpr hs.2).trans_le hr⟩
  exact isDesingularizingOn_coe_iff.mpr
    ⟨hZero, fun s hs ↦ hNonneg s (hHalf hs), hCont.mono hHalf,
      hConcave.subset hHalf (convex_Ico _ _), hSmooth.mono hOpen, fun s hs ↦ hPos s (hOpen hs)⟩

/-- On the common positive window, the derivative of a finite sum of desingularizers
is the sum of the derivatives of the admissible summands. -/
private lemma deriv_finsetSum_of_isDesingularizingOn {ι : Type*} {T : Finset ι} {r s : ℝ}
    {φ : ι → ℝ → ℝ} (hφ : ∀ i ∈ T, IsDesingularizingOn (r : EReal) (φ i))
    (hs : s ∈ Set.Ioo 0 r) :
    deriv (fun z ↦ ∑ i ∈ T, φ i z) s = ∑ i ∈ T, deriv (φ i) s := by
  -- A strictly positive derivative implies differentiability at the evaluation point.
  exact deriv_fun_sum fun i hi ↦ differentiableAt_of_deriv_ne_zero
    ((hφ i hi).deriv_pos hs.1 (EReal.coe_lt_coe_iff.mpr hs.2)).ne'

/-- A sum of admissible desingularizers over a nonempty finite
family is admissible at their common real cutoff. -/
theorem isDesingularizingOn_finsetSum {ι : Type*} {T : Finset ι} {r : ℝ}
    {φ : ι → ℝ → ℝ} (hT : T.Nonempty) (hφ : ∀ i ∈ T, IsDesingularizingOn (r : EReal) (φ i)) :
    IsDesingularizingOn (r : EReal) (fun s ↦ ∑ i ∈ T, φ i s) := by
  -- All summands use the same real intervals, so the regularity conditions add directly.
  have hFields i hi := isDesingularizingOn_coe_iff.mp (hφ i hi)
  refine isDesingularizingOn_coe_iff.mpr
    ⟨Finset.sum_eq_zero (fun i hi ↦ (hFields i hi).1),
      fun s hs ↦ Finset.sum_nonneg (fun i hi ↦ (hFields i hi).2.1 s hs),
      continuousOn_finsetSum T (fun i hi ↦ (hFields i hi).2.2.1), ?_,
      ContDiffOn.sum (fun i hi ↦ (hFields i hi).2.2.2.2.1), ?_⟩
  · -- Sum the concavity inequalities at the same two points and weights.
    refine ⟨convex_Ico _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simpa only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] using
      (Finset.sum_le_sum fun i hi ↦ (hFields i hi).2.2.2.1.2 hx hy ha hb hab)
  · -- Nonemptiness ensures that the sum of strictly positive derivatives is positive.
    intro s hs
    rw [deriv_finsetSum_of_isDesingularizingOn hφ hs]
    exact Finset.sum_pos (fun i hi ↦ (hFields i hi).2.2.2.2.2 s hs) hT

/-- The power desingularizer is admissible on the whole
nonnegative half-line when `0 < c` and `1 ≤ p`. -/
theorem isDesingularizingOn_top_klPowerDesingularizer {c p : ℝ}
    (hc : 0 < c) (hp : 1 ≤ p) :
    IsDesingularizingOn ⊤ (klPowerDesingularizer c p) := by
  have hpPos := zero_lt_one.trans_le hp
  have hExpPos : 0 < 1 / p := div_pos zero_lt_one hpPos
  have hExpLe : 1 / p ≤ 1 := by
    rw [div_le_iff₀ hpPos, one_mul]
    exact hp
  have hFactor : 0 ≤ p * c ^ (-(1 / p)) :=
    mul_nonneg hpPos.le (Real.rpow_nonneg hc.le _)
  -- At the top threshold the windows are exactly the nonnegative and positive half-lines.
  have hWindow : {s : ℝ | 0 ≤ s ∧ (s : EReal) < ⊤} = Set.Ici 0 := by
    ext x
    simp only [mem_ofPred_eq, EReal.coe_lt_top, and_true, Set.mem_Ici]
  have hPositiveWindow : {s : ℝ | 0 < s ∧ (s : EReal) < ⊤} = Set.Ioi 0 := by
    ext x
    simp only [mem_ofPred_eq, EReal.coe_lt_top, and_true, Set.mem_Ioi]
  unfold IsDesingularizingOn
  dsimp only
  rw [hWindow, hPositiveWindow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [klPowerDesingularizer, Real.rpow_eq_pow, Real.zero_rpow hExpPos.ne', mul_zero]
  · exact fun s hs ↦ mul_nonneg hFactor (Real.rpow_nonneg hs _)
  · exact (continuous_const.mul (Real.continuous_rpow_const hExpPos.le)).continuousOn
  · simpa only [Pi.smul_apply, smul_eq_mul] using!
      (Real.concaveOn_rpow hExpPos.le hExpLe).smul hFactor
  · have hPower : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ (1 / p)) (Set.Ioi 0) :=
      contDiffOn_fun_id.rpow_const_of_ne (fun _ hs ↦ (Set.mem_Ioi.mp hs).ne')
    exact contDiffOn_const.mul hPower
  · intro s hs
    have hsPos := Set.mem_Ioi.mp hs
    exact deriv_klPowerDesingularizer_pos hc hpPos hsPos

/-- A linear function of positive slope is a desingularizer on the level window
with any real cutoff. -/
theorem IsDesingularizingOn.linear_coe {η a : ℝ} (ha : 0 < a) :
    IsDesingularizingOn (η : EReal) (fun s ↦ a * s) := by
  -- Use the scalar interval spellings to obtain concavity from the identity function.
  have hwindow : {s : ℝ | 0 ≤ s ∧ (s : EReal) < (η : EReal)} = Ico 0 η := by
    ext s
    simp only [mem_ofPred_eq, mem_Ico, EReal.coe_lt_coe_iff]
  have hdiff : ContDiff ℝ 1 (fun s : ℝ ↦ a * s) := contDiff_const.mul contDiff_id
  unfold IsDesingularizingOn
  dsimp only
  rw [hwindow]
  refine ⟨mul_zero a, fun s hs ↦ mul_nonneg ha.le hs.1, hdiff.continuous.continuousOn,
    (concaveOn_id (convex_Ico 0 η)).smul ha.le, hdiff.contDiffOn, ?_⟩
  intro s _
  rwa [deriv_const_mul_id]

/-- A desingularizer is strictly increasing on the
half-open level window, including its left endpoint. -/
theorem IsDesingularizingOn.strictMonoOn {η : EReal} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) : StrictMonoOn φ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} := by
  -- Positive derivative is needed only on the interior of the convex window.
  refine strictMonoOn_of_deriv_pos hφ.2.2.2.1.1 hφ.2.2.1 fun s hs ↦ ?_
  have hsubset : {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hpos := interior_mono hsubset hs
  rw [interior_Ici] at hpos
  have hw : s ∈ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} := interior_subset hs
  exact hφ.deriv_pos hpos hw.2

/-- A desingularizer reflects convergence to an
interior level for inputs eventually in the half-open window. -/
theorem IsDesingularizingOn.tendsto_of_tendsto_comp {η : EReal} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) {ι : Type*} {l : Filter ι} {r : ι → ℝ} {s : ℝ}
    (hs : 0 < s) (hsη : (s : EReal) < η)
    (hr : ∀ᶠ i in l, 0 ≤ r i ∧ (r i : EReal) < η)
    (h : Tendsto (φ ∘ r) l (𝓝 (φ s))) : Tendsto r l (𝓝 s) := by
  -- In each prescribed neighborhood choose a smaller bracket within the strict window.
  refine tendsto_def.mpr fun V hV ↦ ?_
  have hopen : IsOpen {t : ℝ | 0 < t ∧ (t : EReal) < η} :=
    isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)
  have hwindow := hopen.mem_nhds ⟨hs, hsη⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV hwindow)
  have hw : ∀ t ∈ Ioo a b, t ∈ {u : ℝ | 0 ≤ u ∧ (u : EReal) < η} :=
    fun t ht ↦ ⟨(hab ht).2.1.le, (hab ht).2.2⟩
  obtain ⟨a', haa', ha's⟩ := exists_between ha
  obtain ⟨b', hsb', hb'b⟩ := exists_between hb
  have ha' := hw a' ⟨haa', ha's.trans hb⟩
  have hb' := hw b' ⟨ha.trans hsb', hb'b⟩
  have hs' := hw s ⟨ha, hb⟩
  -- Comparison in the image bracket forces comparison in the original bracket.
  have himage := h.eventually (Ioo_mem_nhds (hφ.strictMonoOn ha' hs' ha's)
    (hφ.strictMonoOn hs' hb' hsb'))
  filter_upwards [hr, himage] with i hri hi
  have hleft := (hφ.strictMonoOn.lt_iff_lt ha' hri).mp hi.1
  have hright := (hφ.strictMonoOn.lt_iff_lt hri hb').mp hi.2
  exact (hab ⟨haa'.trans hleft, hright.trans hb'b⟩).1

/-- The tangent at a positive gap bounds the desingularizer's
drop from that gap to any smaller nonnegative gap. -/
theorem IsDesingularizingOn.deriv_mul_sub_le_drop {φ : ℝ → ℝ} {r s t : ℝ}
    (hφ : IsDesingularizingOn (r : EReal) φ) (hs : s ∈ Ioo 0 r) (ht : 0 ≤ t) (hts : t ≤ s) :
    deriv φ s * (s - t) ≤ φ s - φ t := by
  -- For distinct gaps use the slope ending at `s`; coincident gaps have zero drop.
  rcases hts.eq_or_lt with rfl | hts
  · simp only [sub_self, mul_zero, le_refl]
  obtain ⟨_, _, _, hConcave, hSmooth, _⟩ := isDesingularizingOn_coe_iff.mp hφ
  have hDifferentiable := (hSmooth.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt_one
  have hSlope := hConcave.deriv_le_slope ⟨ht, hts.trans hs.2⟩ ⟨hs.1.le, hs.2⟩ hts hDifferentiable
  rw [slope_def_field] at hSlope
  exact (le_div_iff₀ (sub_pos.mpr hts)).mp hSlope

end KurdykaLojasiewicz
