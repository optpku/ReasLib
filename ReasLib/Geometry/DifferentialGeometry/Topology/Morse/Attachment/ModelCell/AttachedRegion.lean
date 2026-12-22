/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ModelCell.NormalForm
import ReasLib.Analysis.SpecialFunctions.SmoothTransitionBounds

/-! # The smoothly capped model region

A smooth cap replaces the corner where the handle meets the lower sublevel. Radial stretching
and its damped variants compare the capped region with the upper sublevel, while rounding
the sharp union gives a homeomorphism onto the capped region. -/

namespace DifferentialGeometry.Topology.Morse

open Filter
open DifferentialGeometry.Topology.Handle
open scoped _root_.Topology

noncomputable section

namespace CellAttachment

namespace Real

open Set Function Polynomial

theorem smoothTransition_deriv_eq {x : ℝ} (_hx0 : 0 < x) (_hx1 : x < 1) :
    deriv Real.smoothTransition x =
      (expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by
  exact _root_.Real.smoothTransition.deriv_eq x

theorem smoothTransition_deriv_le_forty (x : ℝ) : deriv Real.smoothTransition x ≤ 40 := by
  exact (_root_.Real.smoothTransition.deriv_le_two x).trans (by norm_num)

end Real

private theorem one_add_sub_one_mul_mem_Icc {U β : ℝ} (hU : 1 ≤ U)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 + (U - 1) * β ∧ 1 + (U - 1) * β ≤ U := by
  constructor
  · exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hU) hβ.1)
  · calc
      1 + (U - 1) * β ≤ 1 + (U - 1) * 1 :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hβ.2 (sub_nonneg.mpr hU))
      _ = U := by ring

private theorem one_add_sub_one_mul_sq_le {U β : ℝ} (hU : 1 ≤ U)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (1 + (U - 1) * β) ^ 2 ≤ U ^ 2 := by
  have hbounds := one_add_sub_one_mul_mem_Icc hU hβ
  exact (sq_le_sq₀ hbounds.1 (le_trans zero_le_one hU)).2 hbounds.2

noncomputable def smoothCap (ε r δ : ℝ) (t : ℝ) : ℝ :=
  r ^ 2 + (t - 2 * ε - r ^ 2) * Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ))

theorem smoothCap_contDiff (ε r δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothCap ε r δ) := by
  have hcomp : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => r ^ 2 + (t - 2 * ε - r ^ 2) * Real.smoothTransition
        ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ))) := by
    fun_prop
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
    r ^ 2 + (t - 2 * ε - r ^ 2) * Real.smoothTransition
      ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)))
  exact hcomp

theorem smoothCap_lower {ε r δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ r ^ 2 + 2 * ε - δ) :
    smoothCap ε r δ t = r ^ 2 := by
  dsimp [smoothCap]
  have harg : (t - (r ^ 2 + 2 * ε - δ)) / (2 * δ) ≤ 0 := by
    have hden : 0 < 2 * δ := by positivity
    exact (div_le_iff₀ hden).2 (by nlinarith only [ht])
  rw [Real.smoothTransition.zero_of_nonpos harg]
  simp

theorem smoothCap_upper {ε r δ t : ℝ} (hδ : 0 < δ) (ht : r ^ 2 + 2 * ε + δ ≤ t) :
    smoothCap ε r δ t = t - 2 * ε := by
  dsimp [smoothCap]
  have harg : 1 ≤ (t - (r ^ 2 + 2 * ε - δ)) / (2 * δ) := by
    have hden : 0 < 2 * δ := by positivity
    exact (le_div_iff₀ hden).2 (by nlinarith only [ht])
  rw [Real.smoothTransition.one_of_one_le harg]
  ring

theorem smoothCap_pos {ε r δ t : ℝ} (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    0 < smoothCap ε r δ t := by
  by_cases ht₁ : t ≤ r ^ 2 + 2 * ε - δ
  · rw [smoothCap_lower hδ0 ht₁]
    nlinarith
  · by_cases ht₂ : r ^ 2 + 2 * ε + δ ≤ t
    · rw [smoothCap_upper hδ0 ht₂]
      nlinarith only [hδ0, hδr, ht₂]
    · have hmid : r ^ 2 + 2 * ε - δ < t ∧ t < r ^ 2 + 2 * ε + δ := by
        constructor <;> linarith
      dsimp [smoothCap]
      have hτ : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
        Real.smoothTransition.nonneg _
      have hτle : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ 1 :=
        Real.smoothTransition.le_one _
      have hneg : r ^ 2 + 2 * ε - δ - 2 * ε - r ^ 2 ≤ t - 2 * ε - r ^ 2 := by
        nlinarith only [hmid.1]
      have hlo : r ^ 2 + (t - 2 * ε - r ^ 2) * Real.smoothTransition
          ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≥ r ^ 2 - δ := by
        have hdelta : t - 2 * ε - r ^ 2 ≥ -δ := by
          nlinarith only [hmid.1]
        by_cases hsign : t - 2 * ε - r ^ 2 ≤ 0
        · have hprod : (t - 2 * ε - r ^ 2) * Real.smoothTransition
              ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≥
              t - 2 * ε - r ^ 2 := by
            simpa using mul_le_mul_of_nonpos_left hτle hsign
          nlinarith only [hprod, hdelta]
        · have hprod : 0 ≤ (t - 2 * ε - r ^ 2) * Real.smoothTransition
              ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
            mul_nonneg (le_of_lt (lt_of_not_ge hsign)) hτ
          nlinarith only [hδ0, hprod]
      nlinarith only [hlo, hδr]

theorem smoothCap_le_max {ε r δ t : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    smoothCap ε r δ t ≤ max (r ^ 2) t := by
  by_cases ht₁ : t ≤ r ^ 2 + 2 * ε - δ
  · rw [smoothCap_lower hδ ht₁]
    exact le_max_left (r ^ 2) t
  · by_cases ht₂ : r ^ 2 + 2 * ε + δ ≤ t
    · rw [smoothCap_upper hδ ht₂]
      exact le_trans (by nlinarith only [hε]) (le_max_right (r ^ 2) t)
    · have hmid : r ^ 2 + 2 * ε - δ < t ∧ t < r ^ 2 + 2 * ε + δ := by
        constructor <;> linarith
      dsimp [smoothCap]
      have hτ : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
        Real.smoothTransition.nonneg _
      have hτle : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ 1 :=
        Real.smoothTransition.le_one _
      by_cases hsign : t - 2 * ε - r ^ 2 ≤ 0
      · have hle : r ^ 2 + (t - 2 * ε - r ^ 2) * Real.smoothTransition
            ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ r ^ 2 := by
          nlinarith only [hτ, hsign]
        exact le_trans hle (le_max_left (r ^ 2) t)
      · have hle : r ^ 2 + (t - 2 * ε - r ^ 2) * Real.smoothTransition
            ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ t - 2 * ε := by
          nlinarith only [hτle, hsign]
        exact le_trans (le_trans hle (by nlinarith only [hε])) (le_max_right (r ^ 2) t)

private theorem one_le_sqrt_add_sq_div_smoothCap {ε r δ t : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hδr : δ < r ^ 2) (ht : 0 ≤ t) :
    1 ≤ Real.sqrt ((t + r ^ 2) / smoothCap ε r δ t) := by
  have hsc : 0 < smoothCap ε r δ t := smoothCap_pos hδ hδr
  have hmax : max (r ^ 2) t ≤ t + r ^ 2 := by
    rw [max_le_iff]
    exact ⟨le_add_of_nonneg_left ht, le_add_of_nonneg_right (sq_nonneg r)⟩
  have hle : smoothCap ε r δ t ≤ t + r ^ 2 :=
    le_trans (smoothCap_le_max hε hδ) hmax
  exact (Real.le_sqrt zero_le_one (div_nonneg (add_nonneg ht (sq_nonneg r)) hsc.le)).2 (by
    norm_num
    rw [one_le_div hsc]
    exact hle)

noncomputable def modelAttachedFunction {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ) (y : MorseModel n) : ℝ :=
  c + (1 / 2) * (‖posPart hk y‖ ^ (2 : ℕ) - smoothCap ε r δ (‖negPart hk y‖ ^ (2 : ℕ)))

noncomputable def modelAttachedRegion {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) : Set (MorseModel n) :=
  {y : MorseModel n | ‖posPart hk y‖ ^ (2 : ℕ) ≤ smoothCap ε r δ (‖negPart hk y‖ ^ (2 : ℕ))}

theorem modelAttachedRegion_eq_sublevel {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ) :
    modelAttachedRegion hk ε r δ = sublevel (modelAttachedFunction hk c ε r δ) c := by
  ext y
  change ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) ↔
    c + (1 / 2) * (‖posPart hk y‖ ^ 2 - smoothCap ε r δ (‖negPart hk y‖ ^ 2)) ≤ c
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem modelAttachedRegion_iff_sublevel {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ) (y : MorseModel n) :
    y ∈ modelAttachedRegion hk ε r δ ↔ modelAttachedFunction hk c ε r δ y ≤ c := by
  have heq : (y ∈ modelAttachedRegion hk ε r δ) =
      (y ∈ sublevel (modelAttachedFunction hk c ε r δ) c) :=
    congrArg (fun s : Set (MorseModel n) => y ∈ s)
      (modelAttachedRegion_eq_sublevel hk c ε r δ)
  rw [show (y ∈ sublevel (modelAttachedFunction hk c ε r δ) c) =
      (modelAttachedFunction hk c ε r δ y ≤ c) from rfl] at heq
  exact Iff.of_eq heq

theorem morseNormalForm_le_upper_of_mem_attachedRegion {n k : ℕ} (hk : k ≤ n)
    (c ε r δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) {y : MorseModel n}
    (hy : y ∈ modelAttachedRegion hk ε r δ) :
    morseNormalForm hk c y ≤ c + r ^ 2 / 2 := by
  have hsc := smoothCap_le_max (ε := ε) (r := r) (δ := δ)
    (t := ‖negPart hk y‖ ^ 2) hε hδ
  have hpos : ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    simpa [modelAttachedRegion] using hy
  have hmax : max (r ^ 2) (‖negPart hk y‖ ^ 2) ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    rw [max_le_iff]
    constructor <;> nlinarith only [sq_nonneg ‖negPart hk y‖]
  have hle : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    nlinarith only [hpos, hsc, hmax]
  have hf : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) :=
    morseNormalForm_split hk c y
  rw [hf]
  nlinarith only [hle]

theorem contDiff_modelAttachedFunction {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (modelAttachedFunction hk c ε r δ) := by
  have hnormNeg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    fun_prop
  have hnormPos : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ j : Fin (n - k), (posPart hk y j) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
    fun_prop
  have hcap : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    (smoothCap_contDiff ε r δ).comp hnormNeg
  have hmain : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => c + (1 / 2) * (‖posPart hk y‖ ^ 2 - smoothCap ε r δ (‖negPart hk y‖ ^ 2))) := by
    exact (contDiff_const.add ((contDiff_const.mul (hnormPos.sub hcap))))
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun y : MorseModel n => c + (1 / 2) * (‖posPart hk y‖ ^ 2 - smoothCap ε r δ (‖negPart hk y‖ ^ 2)))
  exact hmain

theorem smoothCap_nonneg {ε r δ t : ℝ} (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    0 ≤ smoothCap ε r δ t :=
  le_of_lt (smoothCap_pos hδ0 hδr)

noncomputable def modelAttachedStretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2))) •
      posPart hk y)

noncomputable def modelAttachedUnstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2))) •
      posPart hk y)

theorem modelAttachedStretch_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) (y : MorseModel n) :
    negPart hk (modelAttachedStretch hk ε r δ y) = negPart hk y := by
  dsimp [modelAttachedStretch]
  rw [negPart_recombine]

theorem modelAttachedStretch_posPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) (y : MorseModel n) :
    posPart hk (modelAttachedStretch hk ε r δ y) =
      (Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2))) •
        posPart hk y := by
  dsimp [modelAttachedStretch]
  rw [posPart_recombine]

theorem modelAttachedStretch_negPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n) :
    ‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ (2 : ℕ) = ‖negPart hk y‖ ^ (2 : ℕ) := by
  have hne : ‖negPart hk (modelAttachedStretch hk ε r δ y)‖ = ‖negPart hk y‖ := by
    exact congrArg (norm : EuclideanSpace ℝ (Fin k) → ℝ)
      (modelAttachedStretch_negPart hk ε r δ y)
  simp [hne]

theorem modelAttachedUnstretch_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) (y : MorseModel n) :
    negPart hk (modelAttachedUnstretch hk ε r δ y) = negPart hk y := by
  dsimp [modelAttachedUnstretch]
  rw [negPart_recombine]

theorem modelAttachedUnstretch_negPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n) :
    ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ (2 : ℕ) = ‖negPart hk y‖ ^ (2 : ℕ) := by
  have hne : ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ = ‖negPart hk y‖ := by
    exact congrArg (norm : EuclideanSpace ℝ (Fin k) → ℝ)
      (modelAttachedUnstretch_negPart hk ε r δ y)
  simp [hne]

theorem modelAttachedUnstretch_posPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) (y : MorseModel n) :
    posPart hk (modelAttachedUnstretch hk ε r δ y) =
      (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2))) •
        posPart hk y := by
  dsimp [modelAttachedUnstretch]
  rw [posPart_recombine]

theorem modelAttachedStretch_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n) :
    ‖posPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 =
      (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
        ‖posPart hk y‖ ^ 2 := by
  rw [modelAttachedStretch_posPart]
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  rw [Real.sq_sqrt (div_nonneg (smoothCap_nonneg hδ0 hδr)
    (by positivity : 0 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2))]

theorem modelAttachedUnstretch_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n) :
    ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 =
      ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
        ‖posPart hk y‖ ^ 2 := by
  rw [modelAttachedUnstretch_posPart]
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  rw [Real.sq_sqrt (div_nonneg (by positivity : 0 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2)
    (smoothCap_nonneg hδ0 hδr))]

theorem modelAttachedStretch_mem {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (y : MorseModel n) (hy : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2) :
    modelAttachedStretch hk ε r δ y ∈ modelAttachedRegion hk ε r δ := by
  dsimp [modelAttachedRegion]
  have hneg' : ‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ (2 : ℕ) = ‖negPart hk y‖ ^ (2 : ℕ) :=
    modelAttachedStretch_negPart_norm_sq hk ε r δ y
  have hden : 0 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
  have hnonneg : 0 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2) := by
    exact div_nonneg (smoothCap_nonneg hδ0 hδr) (le_of_lt hden)
  have hmain : (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
        ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    have hle' : (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
          ‖posPart hk y‖ ^ 2 ≤
        (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
          (‖negPart hk y‖ ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left hy hnonneg
    rwa [div_mul_cancel₀ (smoothCap ε r δ (‖negPart hk y‖ ^ 2)) (ne_of_gt hden)] at hle'
  calc
    ‖posPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2
        = (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
            ‖posPart hk y‖ ^ 2 :=
      modelAttachedStretch_posPart_norm_sq hk ε r δ hδ0 hδr y
    _ ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := hmain
    _ = smoothCap ε r δ (‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2) :=
      congrArg (smoothCap ε r δ) hneg'.symm

theorem modelAttachedUnstretch_mem {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) (hδ0 : 0 < δ)
    (hδr : δ < r ^ 2) (y : MorseModel n) (hy : y ∈ modelAttachedRegion hk ε r δ) :
    ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
  dsimp [modelAttachedRegion] at hy
  have hnorm := modelAttachedUnstretch_posPart_norm_sq hk ε r δ hδ0 hδr y
  rw [hnorm]
  have hs : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
    smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
  have hnonneg : 0 ≤ (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    exact div_nonneg (by positivity : 0 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2) (le_of_lt hs)
  have hmain : ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
        ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    have hle' : ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
          ‖posPart hk y‖ ^ 2 ≤
        ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
          smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hy hnonneg
    rwa [div_mul_cancel₀ (‖negPart hk y‖ ^ 2 + r ^ 2) (ne_of_gt hs)] at hle'
  exact hmain

theorem modelAttachedUnstretch_norm_sq_le {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelAttachedRegion hk ε r δ) :
    morseNorm n (modelAttachedUnstretch hk ε r δ y) ^ 2 ≤
      2 * ‖negPart hk y‖ ^ 2 + r ^ 2 := by
  have hneg := modelAttachedUnstretch_negPart_norm_sq hk ε r δ y
  have hmem := modelAttachedUnstretch_mem hk ε r δ hδ0 hδr y hy
  have hnorm := morseNorm_sq_eq_negPart_add_posPart hk (modelAttachedUnstretch hk ε r δ y)
  rw [hnorm, hneg]
  nlinarith only [hmem]

theorem modelAttachedUnstretch_stretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (y : MorseModel n) :
    modelAttachedUnstretch hk ε r δ (modelAttachedStretch hk ε r δ y) = y := by
  let s : ℝ := smoothCap ε r δ (‖negPart hk y‖ ^ 2)
  let t : ℝ := ‖negPart hk y‖ ^ 2
  have hs : 0 < s := by
    dsimp [s]
    exact smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
  have ht : 0 < t + r ^ 2 := by
    dsimp [t]
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
  have hnonneg1 : 0 ≤ s / (t + r ^ 2) := div_nonneg (le_of_lt hs) (le_of_lt ht)
  have hnonneg2 : 0 ≤ (t + r ^ 2) / s := div_nonneg (le_of_lt ht) (le_of_lt hs)
  have hsq : (Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s)) ^ 2 = 1 := by
    rw [mul_pow]
    rw [Real.sq_sqrt hnonneg1]
    rw [Real.sq_sqrt hnonneg2]
    field_simp [ne_of_gt hs, ne_of_gt ht]
  have hnonneg' : 0 ≤ Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s) := by positivity
  have hscalar : Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s) = 1 := by
    have hsq' : (Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s)) ^ 2 = (1 : ℝ) ^ 2 := by
      simpa using hsq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq').resolve_right (by nlinarith only [hnonneg'])
  calc
    modelAttachedUnstretch hk ε r δ (modelAttachedStretch hk ε r δ y) =
        recombine hk (negPart hk (modelAttachedUnstretch hk ε r δ (modelAttachedStretch hk ε r δ y)))
          (posPart hk (modelAttachedUnstretch hk ε r δ (modelAttachedStretch hk ε r δ y))) :=
      (recombine_decompose hk (modelAttachedUnstretch hk ε r δ (modelAttachedStretch hk ε r δ y))).symm
    _ = recombine hk (negPart hk y) (posPart hk y) := by
      congr 1
      · simp [modelAttachedUnstretch_negPart, modelAttachedStretch_negPart]
      · have hneg : ‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 = t := by
          dsimp [t]
          exact modelAttachedStretch_negPart_norm_sq hk ε r δ y
        have hpos1 : posPart hk (modelAttachedStretch hk ε r δ y) =
            Real.sqrt (s / (t + r ^ 2)) • posPart hk y := by
          dsimp [s, t]
          exact modelAttachedStretch_posPart hk ε r δ y
        have hpos2 : posPart hk (modelAttachedUnstretch hk ε r δ (modelAttachedStretch hk ε r δ y)) =
            Real.sqrt ((t + r ^ 2) / s) • posPart hk (modelAttachedStretch hk ε r δ y) := by
          dsimp [s, t]
          rw [modelAttachedUnstretch_posPart]
          rw [hneg]
        rw [hpos2, hpos1, smul_smul, mul_comm, hscalar, one_smul]
    _ = y := recombine_decompose hk y

theorem modelAttachedStretch_unstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (y : MorseModel n) :
    modelAttachedStretch hk ε r δ (modelAttachedUnstretch hk ε r δ y) = y := by
  let s : ℝ := smoothCap ε r δ (‖negPart hk y‖ ^ 2)
  let t : ℝ := ‖negPart hk y‖ ^ 2
  have hs : 0 < s := by
    dsimp [s]
    exact smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
  have ht : 0 < t + r ^ 2 := by
    dsimp [t]
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
  have hnonneg1 : 0 ≤ s / (t + r ^ 2) := div_nonneg (le_of_lt hs) (le_of_lt ht)
  have hnonneg2 : 0 ≤ (t + r ^ 2) / s := div_nonneg (le_of_lt ht) (le_of_lt hs)
  have hsq : (Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s)) ^ 2 = 1 := by
    rw [mul_pow]
    rw [Real.sq_sqrt hnonneg1]
    rw [Real.sq_sqrt hnonneg2]
    field_simp [ne_of_gt hs, ne_of_gt ht]
  have hnonneg' : 0 ≤ Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s) := by positivity
  have hscalar : Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s) = 1 := by
    have hsq' : (Real.sqrt (s / (t + r ^ 2)) * Real.sqrt ((t + r ^ 2) / s)) ^ 2 = (1 : ℝ) ^ 2 := by
      simpa using hsq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq').resolve_right (by nlinarith only [hnonneg'])
  calc
    modelAttachedStretch hk ε r δ (modelAttachedUnstretch hk ε r δ y) =
        recombine hk (negPart hk (modelAttachedStretch hk ε r δ (modelAttachedUnstretch hk ε r δ y)))
          (posPart hk (modelAttachedStretch hk ε r δ (modelAttachedUnstretch hk ε r δ y))) :=
      (recombine_decompose hk (modelAttachedStretch hk ε r δ (modelAttachedUnstretch hk ε r δ y))).symm
    _ = recombine hk (negPart hk y) (posPart hk y) := by
      congr 1
      · simp [modelAttachedStretch_negPart, modelAttachedUnstretch_negPart]
      · have hneg : ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 = t := by
          dsimp [t]
          exact modelAttachedUnstretch_negPart_norm_sq hk ε r δ y
        have hpos1 : posPart hk (modelAttachedUnstretch hk ε r δ y) =
            Real.sqrt ((t + r ^ 2) / s) • posPart hk y := by
          dsimp [s, t]
          exact modelAttachedUnstretch_posPart hk ε r δ y
        have hpos2 : posPart hk (modelAttachedStretch hk ε r δ (modelAttachedUnstretch hk ε r δ y)) =
            Real.sqrt (s / (t + r ^ 2)) • posPart hk (modelAttachedUnstretch hk ε r δ y) := by
          dsimp [s, t]
          rw [modelAttachedStretch_posPart]
          rw [hneg]
        rw [hpos2, hpos1, smul_smul, hscalar, one_smul]
    _ = y := recombine_decompose hk y

theorem contDiff_modelAttachedStretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (modelAttachedStretch hk ε r δ) := by
  have hnormNeg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    fun_prop
  have hcap : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    (smoothCap_contDiff ε r δ).comp hnormNeg
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => ‖negPart hk y‖ ^ 2 + r ^ 2) := by
    exact hnormNeg.add (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => r ^ 2))
  have hden_pos : ∀ y : MorseModel n, 0 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    intro y
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) :=
    hcap.div hden (by intro y; exact ne_of_gt (hden_pos y))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) /
        (‖negPart hk y‖ ^ 2 + r ^ 2))) :=
    harg.sqrt (by
      intro y
      exact ne_of_gt (div_pos (smoothCap_pos (ε := ε) (r := r) (δ := δ)
        (t := ‖negPart hk y‖ ^ 2) hδ0 hδr) (hden_pos y)))
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcomp : (fun y : MorseModel n => modelAttachedStretch hk ε r δ y i) =
        fun y : MorseModel n => y (negIdx hk ⟨i.val, hi⟩) := by
      funext y
      dsimp [modelAttachedStretch]
      rw [recombine, dite_eq_left hi]
      rfl
    rw [hcomp]
    fun_prop
  · have hcomp : (fun y : MorseModel n => modelAttachedStretch hk ε r δ y i) =
        fun y : MorseModel n =>
          Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
            y (posIdx hk ⟨i.val - k, by
              have hkle : k ≤ i.val := le_of_not_gt hi
              have hi' : i.val < n := i.isLt
              omega⟩) := by
      funext y
      dsimp [modelAttachedStretch]
      rw [recombine, dite_eq_right hi]
      rfl
    rw [hcomp]
    have hcoord : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : MorseModel n => y (posIdx hk ⟨i.val - k, by
          have hkle : k ≤ i.val := le_of_not_gt hi
          have hi' : i.val < n := i.isLt
          omega⟩)) := by
      fun_prop
    exact hsqrt.mul hcoord

theorem contDiff_modelAttachedUnstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (modelAttachedUnstretch hk ε r δ) := by
  have hnormNeg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    fun_prop
  have hcap : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    (smoothCap_contDiff ε r δ).comp hnormNeg
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => ‖negPart hk y‖ ^ 2 + r ^ 2) := by
    exact hnormNeg.add (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => r ^ 2))
  have hden_pos : ∀ y : MorseModel n, 0 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    intro y
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
  have hcap_pos : ∀ y : MorseModel n, 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    intro y
    exact smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    hden.div hcap (by intro y; exact ne_of_gt (hcap_pos y))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2))) :=
    harg.sqrt (by
      intro y
      exact ne_of_gt (div_pos (hden_pos y) (hcap_pos y)))
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcomp : (fun y : MorseModel n => modelAttachedUnstretch hk ε r δ y i) =
        fun y : MorseModel n => y (negIdx hk ⟨i.val, hi⟩) := by
      funext y
      dsimp [modelAttachedUnstretch]
      rw [recombine, dite_eq_left hi]
      rfl
    rw [hcomp]
    fun_prop
  · have hcomp : (fun y : MorseModel n => modelAttachedUnstretch hk ε r δ y i) =
        fun y : MorseModel n =>
          Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
            y (posIdx hk ⟨i.val - k, by
              have hkle : k ≤ i.val := le_of_not_gt hi
              have hi' : i.val < n := i.isLt
              omega⟩) := by
      funext y
      dsimp [modelAttachedUnstretch]
      rw [recombine, dite_eq_right hi]
      rfl
    rw [hcomp]
    have hcoord : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : MorseModel n => y (posIdx hk ⟨i.val - k, by
          have hkle : k ≤ i.val := le_of_not_gt hi
          have hi' : i.val < n := i.isLt
          omega⟩)) := by
      fun_prop
    exact hsqrt.mul hcoord

/-! ## Damping by radius and level -/

noncomputable def modelRoundedUnstretchDamped {n k : ℕ} (hk : k ≤ n) (ε r δ R₀ R₁ : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
      (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
      (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) • posPart hk y)

theorem modelRoundedUnstretchDamped_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ R₀ R₁ : ℝ)
    (y : MorseModel n) :
    negPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) = negPart hk y := by
  dsimp [modelRoundedUnstretchDamped]
  rw [negPart_recombine]

theorem modelRoundedUnstretchDamped_posPart {n k : ℕ} (hk : k ≤ n) (ε r δ R₀ R₁ : ℝ)
    (y : MorseModel n) :
    posPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) =
      (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
        (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) • posPart hk y := by
  dsimp [modelRoundedUnstretchDamped]
  rw [posPart_recombine]

theorem modelRoundedUnstretchDamped_eq_self_of_negPart_large {n k : ℕ} (hk : k ≤ n)
    (ε r δ R₀ R₁ : ℝ) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) {y : MorseModel n} (hy : R₁ ≤ ‖negPart hk y‖) :
    modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y = y := by
  have harg : 1 ≤ (‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2) := by
    have hsq : R₁ ^ 2 ≤ ‖negPart hk y‖ ^ 2 := by
      have hnon : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
      exact sq_le_sq' (by nlinarith only [hR, hR0, hnon]) hy
    have hden : 0 < R₁ ^ 2 - R₀ ^ 2 := by
      have h01 : R₀ ^ 2 < R₁ ^ 2 := by
        have h0 : 0 ≤ R₁ := by nlinarith only [hR, hR0]
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg hR0]
          rw [abs_of_nonneg h0]
          exact hR)
      nlinarith
    exact (one_le_div hden).mpr (by nlinarith only [hsq])
  have hβ₁ : 1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)) = 0 := by
    rw [Real.smoothTransition.one_of_one_le harg]
    norm_num
  dsimp [modelRoundedUnstretchDamped]
  rw [hβ₁]
  ring_nf
  rw [one_smul]
  exact recombine_decompose hk y

theorem modelRoundedUnstretchDamped_eq_self_of_norm_large {n k : ℕ} (hk : k ≤ n)
    (ε r δ R₀ R₁ : ℝ) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) {y : MorseModel n} (hy : R₁ ≤ morseNorm n y) :
    modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y = y := by
  have harg : 1 ≤ (morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2) := by
    have hsq : R₁ ^ 2 ≤ morseNorm n y ^ 2 := by
      have h0 : 0 ≤ R₁ := by nlinarith only [hR, hR0]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg h0, abs_of_nonneg (norm_nonneg _)]
        exact hy)
    have hden : 0 < R₁ ^ 2 - R₀ ^ 2 := by
      have h01 : R₀ ^ 2 < R₁ ^ 2 := by
        have h0 : 0 ≤ R₁ := by nlinarith only [hR, hR0]
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg hR0]
          rw [abs_of_nonneg h0]
          exact hR)
      nlinarith
    exact (one_le_div hden).mpr (by nlinarith only [hsq])
  have hβ₂ : 1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)) = 0 := by
    rw [Real.smoothTransition.one_of_one_le harg]
    norm_num
  dsimp [modelRoundedUnstretchDamped]
  rw [hβ₂]
  ring_nf
  rw [one_smul]
  exact recombine_decompose hk y

theorem contDiff_modelRoundedUnstretchDamped {n k : ℕ} (hk : k ≤ n) (ε r δ R₀ R₁ : ℝ)
    (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) :
    ContDiff ℝ (⊤ : ℕ∞) (modelRoundedUnstretchDamped hk ε r δ R₀ R₁) := by
  have hnormNeg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    fun_prop
  have hcap : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    (smoothCap_contDiff ε r δ).comp hnormNeg
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => ‖negPart hk y‖ ^ 2 + r ^ 2) :=
    hnormNeg.add (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => r ^ 2))
  have hcap_pos : ∀ y : MorseModel n, 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    intro y
    exact smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ hδr
  have hden_pos : ∀ y : MorseModel n, 0 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    intro y
    have hr2 : 0 < r ^ 2 := by nlinarith only [hδ, hδr]
    nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    hden.div hcap (by intro y; exact ne_of_gt (hcap_pos y))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2))) :=
    harg.sqrt (by intro y; exact ne_of_gt (div_pos (hden_pos y) (hcap_pos y)))
  have hβ₁arg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      (‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)) := by
    have hden' : R₁ ^ 2 - R₀ ^ 2 ≠ 0 := by
      have h01 : R₀ ^ 2 < R₁ ^ 2 := by
        have h0 : 0 ≤ R₁ := by nlinarith only [hR, hR0]
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg hR0]
          rw [abs_of_nonneg h0]
          exact hR)
      nlinarith
    exact (hnormNeg.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => R₀ ^ 2))).div_const (R₁ ^ 2 - R₀ ^ 2)
  have hβ₁ : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) :=
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ))).sub
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hβ₁arg)
  have hnormPosSq : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ j : Fin (n - k), (posPart hk y j) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
    fun_prop
  have hnormSq : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => morseNorm n y ^ 2) := by
    rw [show (fun y : MorseModel n => morseNorm n y ^ 2) =
        fun y : MorseModel n => ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 by
      funext y
      exact morseNorm_sq_eq_negPart_add_posPart hk y]
    exact hnormNeg.add hnormPosSq
  have hβ₂arg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      (morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)) := by
    have hden' : R₁ ^ 2 - R₀ ^ 2 ≠ 0 := by
      have h01 : R₀ ^ 2 < R₁ ^ 2 := by
        have h0 : 0 ≤ R₁ := by nlinarith only [hR, hR0]
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg hR0]
          rw [abs_of_nonneg h0]
          exact hR)
      nlinarith
    exact (hnormSq.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => R₀ ^ 2))).div_const (R₁ ^ 2 - R₀ ^ 2)
  have hβ₂ : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) :=
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ))).sub
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hβ₂arg)
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
        (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) := by
    simpa [mul_assoc] using
      ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ))).add
        ((hsqrt.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ)))).mul (hβ₁.mul hβ₂)))
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcomp : (fun y : MorseModel n => modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y i) =
        fun y : MorseModel n => y (negIdx hk ⟨i.val, hi⟩) := by
      funext y
      dsimp [modelRoundedUnstretchDamped]
      rw [recombine, dite_eq_left hi]
      rfl
    rw [hcomp]
    fun_prop
  · have hcomp : (fun y : MorseModel n => modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y i) =
        fun y : MorseModel n =>
          (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
            (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) *
            y (posIdx hk ⟨i.val - k, by
              have hkle : k ≤ i.val := le_of_not_gt hi
              have hi' : i.val < n := i.isLt
              omega⟩) := by
      funext y
      dsimp [modelRoundedUnstretchDamped]
      rw [recombine, dite_eq_right hi]
      rfl
    rw [hcomp]
    have hcoord : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : MorseModel n => y (posIdx hk ⟨i.val - k, by
          have hkle : k ≤ i.val := le_of_not_gt hi
          have hi' : i.val < n := i.isLt
          omega⟩)) := by
      fun_prop
    exact hscale.mul hcoord

theorem modelRoundedUnstretchDamped_mem_upper {n k : ℕ} (hk : k ≤ n) (c ε r δ R₀ R₁ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2)
    {y : MorseModel n} (hy : y ∈ modelAttachedRegion hk ε r δ) :
    morseNormalForm hk c (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) ≤ c + r ^ 2 / 2 := by
  have hsc : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ hδr
  have hU : 1 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    one_le_sqrt_add_sq_div_smoothCap (le_of_lt hε) hδ hδr (sq_nonneg _)
  have hβ₁01 : (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Real.smoothTransition.le_one ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
    · exact sub_le_self (1 : ℝ) (Real.smoothTransition.nonneg ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
  have hβ₂01 : (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Real.smoothTransition.le_one ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
    · exact sub_le_self (1 : ℝ) (Real.smoothTransition.nonneg ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
  have hβ01 : (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
      (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hβ₁01.1 hβ₂01.1
    · exact (mul_le_of_le_one_left hβ₂01.1 hβ₁01.2).trans hβ₂01.2
  have hS : (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
      (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) ^ 2 ≤
      (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    have hUsq : (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2))) ^ 2 =
        (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      exact Real.sq_sqrt (by
        have hnum : 0 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by positivity
        exact div_nonneg hnum (le_of_lt hsc))
    calc
      (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
          smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
          (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) ^ 2 ≤
          (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
            smoothCap ε r δ (‖negPart hk y‖ ^ 2))) ^ 2 := by
        simpa only [mul_assoc] using one_add_sub_one_mul_sq_le hU hβ01
      _ = (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := hUsq
  have hposSq : ‖posPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    rw [modelRoundedUnstretchDamped_posPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    have hSnonneg : 0 ≤ 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
        (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) := by
      simpa only [mul_assoc] using (one_add_sub_one_mul_mem_Icc hU hβ01).1
    rw [abs_of_nonneg hSnonneg]
    rw [mul_pow]
    have hle : ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      simpa [modelAttachedRegion] using hy
    have hmul : ‖posPart hk y‖ ^ 2 *
        (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
          (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) ^ 2 ≤
        smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
          ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := by
      exact mul_le_mul hle hS (by positivity) (by positivity)
    have hmain : smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
        ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) = ‖negPart hk y‖ ^ 2 + r ^ 2 := by
      field_simp [hsc.ne']
    nlinarith only [hmul, hmain]
  have hf : morseNormalForm hk c (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) =
      c + (1 / 2) * (‖posPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
    rw [morseNormalForm_split]
    rw [modelRoundedUnstretchDamped_negPart]
  rw [hf]
  nlinarith only [hposSq]

theorem smoothCap_ge_sub {ε r δ t : ℝ} (hδ : 0 < δ) :
    r ^ 2 - δ ≤ smoothCap ε r δ t := by
  by_cases ht₁ : t ≤ r ^ 2 + 2 * ε - δ
  · rw [smoothCap_lower hδ ht₁]
    nlinarith
  · by_cases ht₂ : r ^ 2 + 2 * ε + δ ≤ t
    · rw [smoothCap_upper hδ ht₂]
      nlinarith
    · have hmid : r ^ 2 + 2 * ε - δ < t ∧ t < r ^ 2 + 2 * ε + δ := by
        constructor <;> linarith
      dsimp [smoothCap]
      have hτ : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
        Real.smoothTransition.nonneg _
      have hτle : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ 1 :=
        Real.smoothTransition.le_one _
      have hdelta : t - 2 * ε - r ^ 2 ≥ -δ := by
        nlinarith only [hmid.1]
      by_cases hsign : t - 2 * ε - r ^ 2 ≤ 0
      · have hprod : (t - 2 * ε - r ^ 2) * Real.smoothTransition
            ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≥ t - 2 * ε - r ^ 2 := by
          simpa using mul_le_mul_of_nonpos_left hτle hsign
        nlinarith only [hprod, hdelta]
      · have hprod : 0 ≤ (t - 2 * ε - r ^ 2) * Real.smoothTransition
            ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
          mul_nonneg (le_of_lt (lt_of_not_ge hsign)) hτ
        nlinarith only [hδ, hprod]

theorem negPart_norm_le_morseNorm {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    ‖negPart hk y‖ ≤ morseNorm n y := by
  have hsq : ‖negPart hk y‖ ^ 2 ≤ morseNorm n y ^ 2 := by
    rw [morseNorm_sq_eq_negPart_add_posPart hk y]
    nlinarith only [sq_nonneg ‖posPart hk y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem posPart_norm_le_morseNorm {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    ‖posPart hk y‖ ≤ morseNorm n y := by
  have hsq : ‖posPart hk y‖ ^ 2 ≤ morseNorm n y ^ 2 := by
    rw [morseNorm_sq_eq_negPart_add_posPart hk y]
    nlinarith only [sq_nonneg ‖negPart hk y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem modelRoundedUnstretchDamped_norm_sq_le {n k : ℕ} (hk : k ≤ n) (ε r δ R₀ R₁ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    {y : MorseModel n} (hy : morseNorm n y ≤ R₁) :
    morseNorm n (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) ^ 2 ≤
      R₁ ^ 2 + R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
  have hsc : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ hδr
  have hU : 1 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    one_le_sqrt_add_sq_div_smoothCap hε hδ hδr (sq_nonneg _)
  have hβ₁01 : (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Real.smoothTransition.le_one ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
    · exact sub_le_self (1 : ℝ) (Real.smoothTransition.nonneg ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
  have hβ₂01 : (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Real.smoothTransition.le_one ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
    · exact sub_le_self (1 : ℝ) (Real.smoothTransition.nonneg ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
  have hβ01 : (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
      (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hβ₁01.1 hβ₂01.1
    · exact (mul_le_of_le_one_left hβ₂01.1 hβ₁01.2).trans hβ₂01.2
  have hSnonneg : 0 ≤ 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
        (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) := by
      simpa only [mul_assoc] using (one_add_sub_one_mul_mem_Icc hU hβ01).1
  have hSsq : (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
      (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) ^ 2 ≤
      (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    have hUsq : (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2))) ^ 2 =
        (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      exact Real.sq_sqrt (by
        have hnum : 0 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by positivity
        exact div_nonneg hnum (le_of_lt hsc))
    calc
      (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
          smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
          (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) ^ 2 ≤
          (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
            smoothCap ε r δ (‖negPart hk y‖ ^ 2))) ^ 2 := by
        simpa only [mul_assoc] using one_add_sub_one_mul_sq_le hU hβ01
      _ = (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := hUsq
  have hposSq : ‖posPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)‖ ^ 2 ≤
      R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
    rw [modelRoundedUnstretchDamped_posPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg hSnonneg]
    rw [mul_pow]
    have hpos_le : ‖posPart hk y‖ ^ 2 ≤ R₁ ^ 2 := by
      have hle := posPart_norm_le_morseNorm hk y
      have hle' : ‖posPart hk y‖ ≤ R₁ := le_trans hle hy
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _)]
        rw [abs_of_nonneg (by nlinarith only [hR0, hR])]
        exact hle')
    have hU2 : (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤
        (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
      have hneg_le : ‖negPart hk y‖ ^ 2 ≤ R₁ ^ 2 := by
        have hle := negPart_norm_le_morseNorm hk y
        have hle' : ‖negPart hk y‖ ≤ R₁ := le_trans hle hy
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _)]
          rw [abs_of_nonneg (by nlinarith only [hR0, hR])]
          exact hle')
      have hscge : r ^ 2 - δ ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_ge_sub hδ
      have hden : 0 < r ^ 2 - δ := by nlinarith only [hδ, hδr]
      have hden' : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := hsc
      rw [div_le_div_iff₀ hden' hden]
      calc
        (‖negPart hk y‖ ^ 2 + r ^ 2) * (r ^ 2 - δ) ≤
            (R₁ ^ 2 + r ^ 2) * (r ^ 2 - δ) :=
          mul_le_mul_of_nonneg_right (add_le_add hneg_le le_rfl) (le_of_lt hden)
        _ ≤ (R₁ ^ 2 + r ^ 2) * smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hscge (by positivity)
    have hmul2 : ‖posPart hk y‖ ^ 2 * (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
          (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) ^ 2 ≤
        R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
      have hmul3 : ‖posPart hk y‖ ^ 2 *
          (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            (1 - Real.smoothTransition ((‖negPart hk y‖ ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) *
            (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) ^ 2 ≤
          R₁ ^ 2 * ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
        mul_le_mul hpos_le hSsq (by positivity) (by positivity)
      have hU2' : R₁ ^ 2 * ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) ≤
          R₁ ^ 2 * ((R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ)) := by
        exact mul_le_mul_of_nonneg_left hU2 (by nlinarith only [hR0, hR])
      have hmain : R₁ ^ 2 * ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) ≤
          R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
        simpa [mul_div_assoc] using hU2'
      exact le_trans hmul3 hmain
    rw [mul_comm]
    exact hmul2
  have hnormSq : morseNorm n (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) ^ 2 =
      ‖negPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)‖ ^ 2 +
        ‖posPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)‖ ^ 2 :=
    morseNorm_sq_eq_negPart_add_posPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)
  have hneg2 : ‖negPart hk (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)‖ ^ 2 ≤ R₁ ^ 2 := by
    rw [modelRoundedUnstretchDamped_negPart]
    have hle := negPart_norm_le_morseNorm hk y
    have hle' : ‖negPart hk y‖ ≤ R₁ := le_trans hle hy
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _)]
      rw [abs_of_nonneg (by nlinarith only [hR0, hR])]
      exact hle')
  rw [hnormSq]
  nlinarith only [hneg2, hposSq]

noncomputable def modelLevelDampedUnstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
      Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) • posPart hk y)

theorem modelLevelDampedUnstretch_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (y : MorseModel n) :
    negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) = negPart hk y := by
  dsimp [modelLevelDampedUnstretch]
  rw [negPart_recombine]

theorem modelLevelDampedUnstretch_posPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (y : MorseModel n) :
    posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) =
      (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) • posPart hk y := by
  dsimp [modelLevelDampedUnstretch]
  rw [posPart_recombine]

theorem modelLevelDampedUnstretch_eq_self_of_deep {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (hε₀ : 0 < ε₀) (y : MorseModel n)
    (hy : morseNormalForm hk c y ≤ c - ε - η) :
    modelLevelDampedUnstretch hk ε r δ c η ε₀ y = y := by
  have hσ : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hε₀)
  calc
    modelLevelDampedUnstretch hk ε r δ c η ε₀ y
        = recombine hk (negPart hk y) (posPart hk y) := by
          dsimp [modelLevelDampedUnstretch]
          rw [hσ]
          simp
    _ = y := recombine_decompose hk y

theorem modelLevelDampedUnstretch_eq_unstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (hε₀ : 0 < ε₀) (y : MorseModel n)
    (hy : c - ε - η + ε₀ ≤ morseNormalForm hk c y) :
    modelLevelDampedUnstretch hk ε r δ c η ε₀ y = modelAttachedUnstretch hk ε r δ y := by
  have hσ : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hε₀]
    nlinarith
  calc
    modelLevelDampedUnstretch hk ε r δ c η ε₀ y
        = recombine hk (negPart hk y)
            (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
              smoothCap ε r δ (‖negPart hk y‖ ^ 2)) • posPart hk y) := by
          dsimp [modelLevelDampedUnstretch]
          rw [hσ]
          ring_nf
    _ = modelAttachedUnstretch hk ε r δ y := by
          dsimp [modelAttachedUnstretch]

theorem contDiff_modelLevelDampedUnstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (hδ : 0 < δ) (hδr : δ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelLevelDampedUnstretch hk ε r δ c η ε₀) := by
  have hnormNeg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    fun_prop
  have hcap : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    (smoothCap_contDiff ε r δ).comp hnormNeg
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => ‖negPart hk y‖ ^ 2 + r ^ 2) :=
    hnormNeg.add (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => r ^ 2))
  have hcap_pos : ∀ y : MorseModel n, 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    intro y
    exact smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ hδr
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    hden.div hcap (by intro y; exact ne_of_gt (hcap_pos y))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2))) :=
    harg.sqrt (by
      intro y
      have hr2 : 0 < r ^ 2 := by nlinarith only [hδ, hδr]
      exact ne_of_gt (div_pos (by positivity) (hcap_pos y)))
  have hnf : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => morseNormalForm hk c y) :=
    by
      have hsplit : (fun y : MorseModel n => morseNormalForm hk c y) =
          fun y : MorseModel n => c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
        funext y
        exact morseNormalForm_split hk c y
      rw [hsplit]
      have hpos : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
        rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
            fun y : MorseModel n => ∑ i : Fin (n - k), (posPart hk y i) ^ 2 by
          funext y
          exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
        fun_prop
      have hneg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
        rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
            fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
          funext y
          exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
        fun_prop
      exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => c)).add
        ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 / 2 : ℝ))).mul
          (hpos.sub hneg))
  have hσarg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (morseNormalForm hk c y - c + ε + η) / ε₀) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : MorseModel n => morseNormalForm hk c y - c + ε + η) :=
      by
        have h' : ContDiff ℝ (⊤ : ℕ∞)
            (fun y : MorseModel n => morseNormalForm hk c y - (c - ε - η)) :=
          hnf.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => c - ε - η))
        convert h' using 1
        ext y
        ring
    exact hlin.div_const ε₀
  have hσ : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => Real.smoothTransition
        ((morseNormalForm hk c y - c + ε + η) / ε₀)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hσarg
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) := by
    simpa [mul_assoc] using
      ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ))).add
        ((hsqrt.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ)))).mul hσ))
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcomp : (fun y : MorseModel n => modelLevelDampedUnstretch hk ε r δ c η ε₀ y i) =
        fun y : MorseModel n => y (negIdx hk ⟨i.val, hi⟩) := by
      funext y
      dsimp [modelLevelDampedUnstretch]
      rw [recombine, dite_eq_left hi]
      rfl
    rw [hcomp]
    fun_prop
  · have hcomp : (fun y : MorseModel n => modelLevelDampedUnstretch hk ε r δ c η ε₀ y i) =
        fun y : MorseModel n =>
          (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) *
            y (posIdx hk ⟨i.val - k, by
              have hkle : k ≤ i.val := le_of_not_gt hi
              have hi' : i.val < n := i.isLt
              omega⟩) := by
      funext y
      dsimp [modelLevelDampedUnstretch]
      rw [recombine, dite_eq_right hi]
      rfl
    rw [hcomp]
    fun_prop

theorem modelLevelDampedUnstretch_mem_upper {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (η ε₀ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelAttachedRegion hk ε r δ) :
    morseNormalForm hk c (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) ≤ c + r ^ 2 / 2 := by
  have hsc : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ hδr
  have hU : 1 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    one_le_sqrt_add_sq_div_smoothCap (le_of_lt hε) hδ hδr (sq_nonneg _)
  have hσ01 : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hfac0 : 0 ≤ 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) := by
    exact (one_add_sub_one_mul_mem_Icc hU hσ01).1
  have hposSq : ‖posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 ≤
      ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    rw [modelLevelDampedUnstretch_posPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg hfac0]
    rw [mul_pow]
    have h1 : ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      simpa [modelAttachedRegion] using hy
    have h2 : ‖posPart hk y‖ ^ 2 *
        (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
          smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) ^ 2 ≤
        smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
          ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := by
      have hsq : (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
          smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) ^ 2 ≤
          (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
        have hsqrt : (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
            smoothCap ε r δ (‖negPart hk y‖ ^ 2))) ^ 2 =
            (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
          Real.sq_sqrt (by
            have hr2 : 0 < r ^ 2 := by nlinarith only [hδ, hδr]
            exact div_nonneg (by positivity) (le_of_lt hsc))
        exact le_trans (one_add_sub_one_mul_sq_le hU hσ01) (le_of_eq hsqrt)
      exact mul_le_mul h1 hsq (by positivity) (by positivity)
    have h3 : smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
        ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) =
        ‖negPart hk y‖ ^ 2 + r ^ 2 := by
      field_simp [ne_of_gt hsc]
    nlinarith only [h2, h3]
  have hnegSq : ‖negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := by
    rw [modelLevelDampedUnstretch_negPart]
  have hsplit := morseNormalForm_split hk c (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)
  rw [hsplit]
  rw [hnegSq]
  nlinarith only [hposSq]

theorem modelLevelDampedUnstretch_norm_sq_le {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (R₁ : ℝ)
    {y : MorseModel n} (hy : morseNorm n y ≤ R₁) :
    morseNorm n (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) ^ 2 ≤
      R₁ ^ 2 + R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
  have hsc : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ hδr
  have hU : 1 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    one_le_sqrt_add_sq_div_smoothCap hε hδ hδr (sq_nonneg _)
  have hσ01 : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hfac0 : 0 ≤ 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) := by
    exact (one_add_sub_one_mul_mem_Icc hU hσ01).1
  have hR₁0 : 0 ≤ R₁ := by
    have hnon : 0 ≤ morseNorm n y := by dsimp [morseNorm]; exact norm_nonneg _
    linarith
  have hpos_le : ‖posPart hk y‖ ^ 2 ≤ R₁ ^ 2 := by
    have hle := posPart_norm_le_morseNorm hk y
    have hle' : ‖posPart hk y‖ ≤ R₁ := le_trans hle hy
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _)]
      rw [abs_of_nonneg hR₁0]
      exact hle')
  have hneg_le : ‖negPart hk y‖ ^ 2 ≤ R₁ ^ 2 := by
    have hle := negPart_norm_le_morseNorm hk y
    have hle' : ‖negPart hk y‖ ≤ R₁ := le_trans hle hy
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _)]
      rw [abs_of_nonneg hR₁0]
      exact hle')
  have hU2 : (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤
      (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
    have hscge : r ^ 2 - δ ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_ge_sub hδ
    have hden : 0 < r ^ 2 - δ := by nlinarith only [hδ, hδr]
    rw [div_le_div_iff₀ hsc hden]
    calc
      (‖negPart hk y‖ ^ 2 + r ^ 2) * (r ^ 2 - δ) ≤
          (R₁ ^ 2 + r ^ 2) * (r ^ 2 - δ) :=
        mul_le_mul_of_nonneg_right (add_le_add hneg_le le_rfl) (le_of_lt hden)
      _ ≤ (R₁ ^ 2 + r ^ 2) * smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hscge (by positivity)
  have hSsq : (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) ^ 2 ≤
      (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
    have hsqrt : (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2))) ^ 2 =
        (‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
      Real.sq_sqrt (by
        have hr2 : 0 < r ^ 2 := by nlinarith only [hδ, hδr]
        exact div_nonneg (by positivity) (le_of_lt hsc))
    exact le_trans (one_add_sub_one_mul_sq_le hU hσ01) (le_trans (le_of_eq hsqrt) hU2)
  have hposSq : ‖posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 ≤
      R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
    rw [modelLevelDampedUnstretch_posPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg hfac0]
    rw [mul_pow]
    have hmul := mul_le_mul hpos_le hSsq (by positivity) (by positivity)
    have hrew : R₁ ^ 2 * ((R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ)) =
        R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
      ring
    rw [hrew] at hmul
    simpa [mul_comm] using hmul
  have hnormSq : morseNorm n (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) ^ 2 =
      ‖negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 +
        ‖posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 :=
    morseNorm_sq_eq_negPart_add_posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)
  have hneg2 : ‖negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 ≤ R₁ ^ 2 := by
    rw [modelLevelDampedUnstretch_negPart]
    exact hneg_le
  rw [hnormSq]
  nlinarith only [hneg2, hposSq]

theorem modelLevelDampedUnstretch_radial_strictMono {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hε₀ : 0 < ε₀)
    {y z : MorseModel n} (hneg : negPart hk y = negPart hk z)
    (hlt : ‖posPart hk y‖ < ‖posPart hk z‖) :
    ‖posPart hk y‖ *
        (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) <
      ‖posPart hk z‖ *
        (1 + (Real.sqrt ((‖negPart hk z‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk z‖ ^ 2)) - 1) *
          Real.smoothTransition ((morseNormalForm hk c z - c + ε + η) / ε₀)) := by
  let A : ℝ := Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2))
  let σy : ℝ := Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)
  let σz : ℝ := Real.smoothTransition ((morseNormalForm hk c z - c + ε + η) / ε₀)
  let Sy : ℝ := 1 + (A - 1) * σy
  let Sz : ℝ := 1 + (A - 1) * σz
  have hcap : smoothCap ε r δ (‖negPart hk y‖ ^ 2) = smoothCap ε r δ (‖negPart hk z‖ ^ 2) := by
    rw [hneg]
  have hnorm : ‖negPart hk y‖ ^ 2 = ‖negPart hk z‖ ^ 2 := by rw [hneg]
  have hU : 1 ≤ A := by
    dsimp [A]
    exact one_le_sqrt_add_sq_div_smoothCap hε hδ hδr (sq_nonneg _)
  have hA0 : 0 ≤ A - 1 := by linarith
  have hA0' : 0 ≤ A := by linarith
  have hσy0 : 0 ≤ σy := by dsimp [σy]; exact Real.smoothTransition.nonneg _
  have hσz0 : 0 ≤ σz := by dsimp [σz]; exact Real.smoothTransition.nonneg _
  have hσle : σy ≤ σz := by
    dsimp [σy, σz]
    apply Real.smoothTransition.monotone
    have hfy : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) :=
      morseNormalForm_split hk c y
    have hfz : morseNormalForm hk c z = c + (1 / 2) * (‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2) :=
      morseNormalForm_split hk c z
    have hsq : ‖posPart hk y‖ ^ 2 < ‖posPart hk z‖ ^ 2 := by
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _)]
        rw [abs_of_nonneg (norm_nonneg _)]
        exact hlt)
    have hsub : ‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2 ≤ ‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2 := by
      rw [hnorm]
      exact sub_le_sub_right (le_of_lt hsq) _
    have hle' : morseNormalForm hk c y - c + ε + η ≤ morseNormalForm hk c z - c + ε + η := by
      rw [hfy, hfz]
      nlinarith only [hsub]
    exact div_le_div_of_nonneg_right hle' (le_of_lt hε₀)
  have hprod_le : (A - 1) * σy ≤ (A - 1) * σz := by
    exact mul_le_mul_of_nonneg_left hσle hA0
  have hSle : Sy ≤ Sz := by
    dsimp [Sy, Sz]
    nlinarith only [hprod_le]
  have hSge1 : 1 ≤ Sy := by
    dsimp [Sy]
    nlinarith only [hU, hσy0]
  have hSge1z : 1 ≤ Sz := by
    dsimp [Sz]
    nlinarith only [hU, hσz0]
  have hmain : ‖posPart hk y‖ * Sy < ‖posPart hk z‖ * Sz := by
    have hSpos : 0 < Sy := lt_of_lt_of_le zero_lt_one hSge1
    have hSposz : 0 < Sz := lt_of_lt_of_le zero_lt_one hSge1z
    have h1 : ‖posPart hk z‖ * Sy ≤ ‖posPart hk z‖ * Sz :=
      mul_le_mul_of_nonneg_left hSle (by positivity : 0 ≤ ‖posPart hk z‖)
    have h2 : ‖posPart hk z‖ * Sy > ‖posPart hk y‖ * Sy := by
      exact (mul_lt_mul_of_pos_right hlt hSpos)
    exact lt_of_lt_of_le h2 h1
  rw [← hcap, ← hnorm]
  simpa [Sy, Sz, A, σy, σz] using hmain

theorem modelLevelDampedUnstretch_injective {n k : ℕ} (hk : k ≤ n)
    (ε r δ : ℝ) (c η ε₀ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hε₀ : 0 < ε₀)
    {y z : MorseModel n}
    (h : modelLevelDampedUnstretch hk ε r δ c η ε₀ y = modelLevelDampedUnstretch hk ε r δ c η ε₀ z) :
    y = z := by
  let S : MorseModel n → ℝ := fun w =>
    1 + (Real.sqrt ((‖negPart hk w‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk w‖ ^ 2)) - 1) *
      Real.smoothTransition ((morseNormalForm hk c w - c + ε + η) / ε₀)
  have hneg : negPart hk y = negPart hk z := by
    have h' := congrArg (negPart hk) h
    rwa [modelLevelDampedUnstretch_negPart, modelLevelDampedUnstretch_negPart] at h'
  have hSpos : ∀ w : MorseModel n, 0 < S w := by
    intro w
    dsimp [S]
    have hU : 1 ≤ Real.sqrt ((‖negPart hk w‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk w‖ ^ 2)) :=
      one_le_sqrt_add_sq_div_smoothCap hε hδ hδr (sq_nonneg _)
    have hσ0 : 0 ≤ Real.smoothTransition ((morseNormalForm hk c w - c + ε + η) / ε₀) :=
      Real.smoothTransition.nonneg _
    nlinarith
  have hSabs : ∀ w : MorseModel n, |S w| = S w := by
    intro w
    exact abs_of_pos (hSpos w)
  have hpos' : S y • posPart hk y = S z • posPart hk z := by
    have h' : posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) =
        posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ z) := congrArg (posPart hk) h
    rw [modelLevelDampedUnstretch_posPart, modelLevelDampedUnstretch_posPart] at h'
    simpa [S] using h'
  have hnorm : ‖posPart hk y‖ * S y = ‖posPart hk z‖ * S z := by
    have hn : ‖S y • posPart hk y‖ = ‖S z • posPart hk z‖ := congrArg norm hpos'
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hSabs y, hSabs z] at hn
    simpa [mul_comm] using hn
  have hnorm_eq : ‖posPart hk y‖ = ‖posPart hk z‖ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := modelLevelDampedUnstretch_radial_strictMono hk ε r δ c η ε₀ hε hδ hδr hε₀ hneg hlt
      have hmono' : ‖posPart hk y‖ * S y < ‖posPart hk z‖ * S z := by
        simpa [S] using hmono
      nlinarith only [hnorm, hmono']
    · have hmono := modelLevelDampedUnstretch_radial_strictMono hk ε r δ c η ε₀ hε hδ hδr hε₀ hneg.symm hgt
      have hmono' : ‖posPart hk z‖ * S z < ‖posPart hk y‖ * S y := by
        simpa [S] using hmono
      nlinarith only [hnorm, hmono']
  have hfac : S y = S z := by
    dsimp [S]
    have hnorm' : ‖negPart hk y‖ ^ 2 = ‖negPart hk z‖ ^ 2 := by rw [hneg]
    have hcap : smoothCap ε r δ (‖negPart hk y‖ ^ 2) = smoothCap ε r δ (‖negPart hk z‖ ^ 2) := by
      rw [hneg]
    have hsqrt : Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) =
        Real.sqrt ((‖negPart hk z‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk z‖ ^ 2)) := by
      rw [hcap, hnorm']
    have hσ : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) =
        Real.smoothTransition ((morseNormalForm hk c z - c + ε + η) / ε₀) := by
      have hfy : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) :=
        morseNormalForm_split hk c y
      have hfz : morseNormalForm hk c z = c + (1 / 2) * (‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2) :=
        morseNormalForm_split hk c z
      have harg : (morseNormalForm hk c y - c + ε + η) / ε₀ =
          (morseNormalForm hk c z - c + ε + η) / ε₀ := by
        have hle' : morseNormalForm hk c y - c + ε + η = morseNormalForm hk c z - c + ε + η := by
          rw [hfy, hfz, hnorm_eq, hnorm']
        rw [hle']
      rw [harg]
    rw [hsqrt, hσ]
  have hpos : posPart hk y = posPart hk z := by
    have hsmul : S y • posPart hk y = S y • posPart hk z := by
      rwa [← hfac] at hpos'
    ext i
    exact mul_left_cancel₀ (ne_of_gt (hSpos y)) (by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (n - k)) => v i) hsmul
      simpa using hc)
  rw [← recombine_decompose hk y, ← recombine_decompose hk z]
  have hpair : (negPart hk y, posPart hk y) = (negPart hk z, posPart hk z) := by
    apply Prod.ext
    · exact hneg
    · exact hpos
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
    recombine hk p.1 p.2) hpair

theorem modelLevelDampedUnstretch_f_le_unstretch_f {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (η ε₀ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n) :
    morseNormalForm hk c (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) ≤
      morseNormalForm hk c (modelAttachedUnstretch hk ε r δ y) := by
  have hU : 1 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    one_le_sqrt_add_sq_div_smoothCap hε hδ hδr (sq_nonneg _)
  have hσ01 : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hfac : 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) ≤
      Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := by
    have hsub : 0 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1 := by linarith
    have hmul := mul_le_of_le_one_right hsub hσ01.2
    nlinarith
  have hfac0 : 0 ≤ 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) := by
    nlinarith only [hU, hσ01.1]
  have hSsqrt0 : 0 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := Real.sqrt_nonneg _
  have hposSq : ‖posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 ≤
      ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 := by
    rw [modelLevelDampedUnstretch_posPart, modelAttachedUnstretch_posPart]
    let a : ℝ := 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)
    let b : ℝ := Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2))
    change ‖a • posPart hk y‖ ^ 2 ≤ ‖b • posPart hk y‖ ^ 2
    have hle : a ≤ b := by
      dsimp [a, b]
      exact hfac
    have ha0 : 0 ≤ a := by
      dsimp [a]
      exact hfac0
    have hb0 : 0 ≤ b := by
      dsimp [b]
      exact hSsqrt0
    calc
      ‖a • posPart hk y‖ ^ 2 = (|a| * ‖posPart hk y‖) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = a ^ 2 * ‖posPart hk y‖ ^ 2 := by
        rw [abs_of_nonneg ha0]
        ring
      _ ≤ b ^ 2 * ‖posPart hk y‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by
          exact sq_le_sq.mpr (by
            calc
              |a| = a := abs_of_nonneg ha0
              _ ≤ b := hle
              _ = |b| := (abs_of_nonneg hb0).symm)) (sq_nonneg _)
      _ = (|b| * ‖posPart hk y‖) ^ 2 := by
        rw [abs_of_nonneg hb0]
        ring
      _ = ‖b • posPart hk y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
  have hnegSq₁ : ‖negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := by
    rw [modelLevelDampedUnstretch_negPart]
  have hnegSq₂ : ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := by
    rw [modelAttachedUnstretch_negPart]
  rw [morseNormalForm_split hk c (modelLevelDampedUnstretch hk ε r δ c η ε₀ y),
    morseNormalForm_split hk c (modelAttachedUnstretch hk ε r δ y)]
  rw [hnegSq₁, hnegSq₂]
  nlinarith only [hposSq]

noncomputable def modelLevelRadiusDampedUnstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ R₀ R₁ : ℝ) (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
      Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
      (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) • posPart hk y)

theorem modelLevelRadiusDampedUnstretch_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ R₀ R₁ : ℝ) (y : MorseModel n) :
    negPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y) = negPart hk y := by
  dsimp [modelLevelRadiusDampedUnstretch]
  rw [negPart_recombine]

theorem modelLevelRadiusDampedUnstretch_eq_levelDamped_of_norm_le {n k : ℕ} (hk : k ≤ n)
    (ε r δ : ℝ) (c η ε₀ R₀ R₁ : ℝ) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (y : MorseModel n)
    (hy : morseNorm n y ≤ R₀) :
    modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y =
      modelLevelDampedUnstretch hk ε r δ c η ε₀ y := by
  have hβ : 1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)) = 1 := by
    have harg : (morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2) ≤ 0 := by
      have hden : 0 < R₁ ^ 2 - R₀ ^ 2 := by
        have hlt : |R₀| < |R₁| := by
          rw [abs_of_nonneg hR0, abs_of_nonneg (le_of_lt (lt_of_le_of_lt hR0 hR))]
          exact hR
        have hsq : R₀ ^ 2 < R₁ ^ 2 := sq_lt_sq.mpr hlt
        nlinarith
      have hsq : morseNorm n y ^ 2 ≤ R₀ ^ 2 := by
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _)]
          rw [abs_of_nonneg hR0]
          exact hy)
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hsq]) (le_of_lt hden)
    rw [Real.smoothTransition.zero_of_nonpos harg]
    norm_num
  have hneg : negPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y) =
      negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) := by
    rw [modelLevelRadiusDampedUnstretch_negPart, modelLevelDampedUnstretch_negPart]
  have hpos : posPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y) =
      posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) := by
    rw [modelLevelRadiusDampedUnstretch, modelLevelDampedUnstretch]
    rw [posPart_recombine, posPart_recombine]
    have hfac : (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
          smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
            (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) =
        (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
          smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)) := by
      rw [hβ]
      ring
    rw [hfac]
  rw [← recombine_decompose hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)]
  rw [← recombine_decompose hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)]
  have hpair : (negPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y),
        posPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)) =
      (negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y),
        posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)) := by
    apply Prod.ext
    · exact hneg
    · exact hpos
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
    recombine hk p.1 p.2) hpair

theorem modelLevelRadiusDampedUnstretch_eq_self_of_norm_large {n k : ℕ} (hk : k ≤ n)
    (ε r δ : ℝ) (c η ε₀ R₀ R₁ : ℝ) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (y : MorseModel n)
    (hy : R₁ ≤ morseNorm n y) :
    modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y = y := by
  have hβ : 1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)) = 0 := by
    have harg : 1 ≤ (morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2) := by
      have hden : 0 < R₁ ^ 2 - R₀ ^ 2 := by
        have hlt : |R₀| < |R₁| := by
          rw [abs_of_nonneg hR0, abs_of_nonneg (le_of_lt (lt_of_le_of_lt hR0 hR))]
          exact hR
        have hsq : R₀ ^ 2 < R₁ ^ 2 := sq_lt_sq.mpr hlt
        nlinarith
      have hsq : R₀ ^ 2 ≤ morseNorm n y ^ 2 := by
        have hle : R₀ ≤ morseNorm n y := le_trans (le_of_lt hR) hy
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg hR0]
          rw [abs_of_nonneg (norm_nonneg _)]
          exact hle)
      exact (le_div_iff₀ hden).mpr (by nlinarith)
    rw [Real.smoothTransition.one_of_one_le harg]
    norm_num
  have hneg : negPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y) = negPart hk y := by
    rw [modelLevelRadiusDampedUnstretch_negPart]
  have hpos : posPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y) = posPart hk y := by
    rw [modelLevelRadiusDampedUnstretch]
    rw [posPart_recombine]
    have hfac : (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
          smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
            (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) = 1 := by
      rw [hβ]
      ring
    rw [hfac]
    simp
  have hpair : (negPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y),
        posPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)) =
      (negPart hk y, posPart hk y) := by
    apply Prod.ext
    · exact hneg
    · exact hpos
  calc
    modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y
        = recombine hk (negPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y))
            (posPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)) := by
          rw [recombine_decompose hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)]
    _ = recombine hk (negPart hk y) (posPart hk y) := by
          simpa using congrArg (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
            recombine hk p.1 p.2) hpair
    _ = y := recombine_decompose hk y

theorem contDiff_modelLevelRadiusDampedUnstretch {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ R₀ R₁ : ℝ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) :
    ContDiff ℝ (⊤ : ℕ∞) (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁) := by
  have hnormNeg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    fun_prop
  have hnormSq : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => morseNorm n y ^ 2) := by
    rw [show (fun y : MorseModel n => morseNorm n y ^ 2) =
        fun y : MorseModel n => ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 by
      funext y
      exact morseNorm_sq_eq_negPart_add_posPart hk y]
    have hnormPosSq : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
      rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
          fun y : MorseModel n => ∑ i : Fin (n - k), (posPart hk y i) ^ 2 by
        funext y
        exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
      fun_prop
    exact hnormNeg.add hnormPosSq
  have hcap : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    (smoothCap_contDiff ε r δ).comp hnormNeg
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => ‖negPart hk y‖ ^ 2 + r ^ 2) :=
    hnormNeg.add (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => r ^ 2))
  have hcap_pos : ∀ y : MorseModel n, 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    intro y
    exact smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ hδr
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    hden.div hcap (by intro y; exact ne_of_gt (hcap_pos y))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2))) :=
    harg.sqrt (by
      intro y
      have hr2 : 0 < r ^ 2 := by nlinarith only [hδ, hδr]
      exact ne_of_gt (div_pos (by positivity) (hcap_pos y)))
  have hnf : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => morseNormalForm hk c y) := by
    have hsplit : (fun y : MorseModel n => morseNormalForm hk c y) =
        fun y : MorseModel n => c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
      funext y
      exact morseNormalForm_split hk c y
    rw [hsplit]
    have hpos : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
      rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
          fun y : MorseModel n => ∑ i : Fin (n - k), (posPart hk y i) ^ 2 by
        funext y
        exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
      fun_prop
    have hneg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := hnormNeg
    exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => c)).add
      ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 / 2 : ℝ))).mul
        (hpos.sub hneg))
  have hσarg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (morseNormalForm hk c y - c + ε + η) / ε₀) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : MorseModel n => morseNormalForm hk c y - c + ε + η) := by
      have h' : ContDiff ℝ (⊤ : ℕ∞)
          (fun y : MorseModel n => morseNormalForm hk c y - (c - ε - η)) :=
        hnf.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => c - ε - η))
      convert h' using 1
      ext y
      ring
    exact hlin.div_const ε₀
  have hσL : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => Real.smoothTransition
        ((morseNormalForm hk c y - c + ε + η) / ε₀)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hσarg
  have hβarg : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)) := by
    have hden' : R₁ ^ 2 - R₀ ^ 2 ≠ 0 := by
      have h01 : R₀ ^ 2 < R₁ ^ 2 := by
        have h0 : 0 ≤ R₁ := by nlinarith only [hR, hR0]
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg hR0]
          rw [abs_of_nonneg h0]
          exact hR)
      nlinarith
    exact (hnormSq.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => R₀ ^ 2))).div_const
      (R₁ ^ 2 - R₀ ^ 2)
  have hβ : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => 1 - Real.smoothTransition
        ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) :=
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ))).sub
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hβarg)
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
        (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) := by
    simpa [mul_assoc] using
      ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ))).add
        ((hsqrt.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 : ℝ)))).mul
          (hσL.mul hβ)))
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcomp : (fun y : MorseModel n => modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y i) =
        fun y : MorseModel n => y (negIdx hk ⟨i.val, hi⟩) := by
      funext y
      dsimp [modelLevelRadiusDampedUnstretch]
      rw [recombine, dite_eq_left hi]
      rfl
    rw [hcomp]
    fun_prop
  · have hcomp : (fun y : MorseModel n => modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y i) =
        fun y : MorseModel n =>
          (1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
            Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
            (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))) *
            y (posIdx hk ⟨i.val - k, by
              have hkle : k ≤ i.val := le_of_not_gt hi
              have hi' : i.val < n := i.isLt
              omega⟩) := by
      funext y
      dsimp [modelLevelRadiusDampedUnstretch]
      rw [recombine, dite_eq_right hi]
      rfl
    rw [hcomp]
    fun_prop

theorem modelLevelRadiusDampedUnstretch_norm_sq_le {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (c η ε₀ R₀ R₁ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r ^ 2)
    {y : MorseModel n} (hy : morseNorm n y ≤ R₁) :
    morseNorm n (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y) ^ 2 ≤
      R₁ ^ 2 + R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) := by
  have hleL := modelLevelDampedUnstretch_norm_sq_le hk ε r δ c η ε₀ hε hδ hδr R₁ hy
  have hβ01 : (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈
      Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    · exact sub_le_self (1 : ℝ) (Real.smoothTransition.nonneg _)
  have hU : 1 ≤ Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
    one_le_sqrt_add_sq_div_smoothCap hε hδ hδr (sq_nonneg _)
  have hσ01 : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hfac_le : 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
        (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ≤
      1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) := by
    exact add_le_add (le_refl 1)
      (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hU) hσ01.1) hβ01.2)
  have hσβ01 : Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
      (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) ∈
        Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hσ01.1 hβ01.1
    · exact le_trans (mul_le_of_le_one_right hσ01.1 hβ01.2) hσ01.2
  have hfac0 : 0 ≤ 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
        Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
        (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2))) := by
    simpa only [mul_assoc] using (one_add_sub_one_mul_mem_Icc hU hσβ01).1
  have hposSq : ‖posPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)‖ ^ 2 ≤
      ‖posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 := by
    rw [modelLevelRadiusDampedUnstretch, modelLevelDampedUnstretch]
    rw [posPart_recombine, posPart_recombine]
    let a : ℝ := 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀) *
          (1 - Real.smoothTransition ((morseNorm n y ^ 2 - R₀ ^ 2) / (R₁ ^ 2 - R₀ ^ 2)))
    let b : ℝ := 1 + (Real.sqrt ((‖negPart hk y‖ ^ 2 + r ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2)) - 1) *
          Real.smoothTransition ((morseNormalForm hk c y - c + ε + η) / ε₀)
    change ‖a • posPart hk y‖ ^ 2 ≤ ‖b • posPart hk y‖ ^ 2
    have hle : a ≤ b := by
      dsimp [a, b]
      exact hfac_le
    have ha0 : 0 ≤ a := by
      dsimp [a]
      exact hfac0
    have hb0 : 0 ≤ b := by
      dsimp [b]
      exact (one_add_sub_one_mul_mem_Icc hU hσ01).1
    calc
      ‖a • posPart hk y‖ ^ 2 = (|a| * ‖posPart hk y‖) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = a ^ 2 * ‖posPart hk y‖ ^ 2 := by
        rw [abs_of_nonneg ha0]
        ring
      _ ≤ b ^ 2 * ‖posPart hk y‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by
          exact sq_le_sq.mpr (by
            calc
              |a| = a := abs_of_nonneg ha0
              _ ≤ b := hle
              _ = |b| := (abs_of_nonneg hb0).symm)) (sq_nonneg _)
      _ = (|b| * ‖posPart hk y‖) ^ 2 := by
        rw [abs_of_nonneg hb0]
        ring
      _ = ‖b • posPart hk y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
  have hnegSq₁ : ‖negPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := by
    rw [modelLevelRadiusDampedUnstretch_negPart]
  have hnegSq₂ : ‖negPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := by
    rw [modelLevelDampedUnstretch_negPart]
  have hnormC : morseNorm n (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y) ^ 2 ≤
      morseNorm n (modelLevelDampedUnstretch hk ε r δ c η ε₀ y) ^ 2 := by
    rw [morseNorm_sq_eq_negPart_add_posPart hk (modelLevelRadiusDampedUnstretch hk ε r δ c η ε₀ R₀ R₁ y)]
    rw [morseNorm_sq_eq_negPart_add_posPart hk (modelLevelDampedUnstretch hk ε r δ c η ε₀ y)]
    rw [hnegSq₁, hnegSq₂]
    nlinarith only [hposSq]
  exact le_trans hnormC hleL

theorem modelRoundedUnstretchDamped_mem_ball {n k : ℕ} (hk : k ≤ n) (ε r δ R₀ R₁ R R' : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hR₁R : R₁ ≤ R) (hRltRp : R < R') (hR'b : R₁ ^ 2 + R₁ ^ 2 * (R₁ ^ 2 + r ^ 2) / (r ^ 2 - δ) < R' ^ 2)
    {y : MorseModel n} (hy : morseNorm n y < R) :
    modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y ∈ Metric.ball (0 : MorseModel n) R' := by
  rw [mem_ball_zero_iff]
  by_cases hy₁ : morseNorm n y ≤ R₁
  · have hb := modelRoundedUnstretchDamped_norm_sq_le hk ε r δ R₀ R₁ hε hδ hδr hR hR0 hy₁
    have hlt : morseNorm n (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) ^ 2 < R' ^ 2 := by
      nlinarith only [hb, hR'b]
    have hnon : 0 ≤ morseNorm n (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) := norm_nonneg _
    have hR'0 : 0 ≤ R' := by
      nlinarith only [hR, hR0, hR₁R, hRltRp]
    have hmain : morseNorm n (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y) < R' := by
      rw [← abs_of_nonneg hnon]
      rw [← abs_of_nonneg hR'0]
      exact sq_lt_sq.mp hlt
    exact lt_of_le_of_lt (morseNorm_piNorm_le (modelRoundedUnstretchDamped hk ε r δ R₀ R₁ y)) hmain
  · have hgt : R₁ < morseNorm n y := lt_of_not_ge hy₁
    have hle : R₁ ≤ morseNorm n y := le_of_lt hgt
    have heq := modelRoundedUnstretchDamped_eq_self_of_norm_large hk ε r δ R₀ R₁ hR hR0 hle
    rw [heq]
    exact lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_trans hy hRltRp)

theorem modelAttachedRegion_contains_handleBelt {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (y : MorseModel n)
    (hy₁ : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε - δ)
    (hy₂ : ‖posPart hk y‖ ^ 2 ≤ r ^ 2) :
    y ∈ modelAttachedRegion hk ε r δ := by
  dsimp [modelAttachedRegion]
  rw [smoothCap_lower hδ0 hy₁]
  exact hy₂

theorem modelAttachedRegion_contains_lowerBelt {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n)
    (hy₁ : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε)
    (hy₂ : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε) :
    y ∈ modelAttachedRegion hk ε r δ := by
  dsimp [modelAttachedRegion]
  have hs : smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≥ ‖negPart hk y‖ ^ 2 - 2 * ε := by
    dsimp [smoothCap]
    have hτ : Real.smoothTransition
        ((‖negPart hk y‖ ^ 2 - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ 1 :=
      Real.smoothTransition.le_one _
    have hcoef : ‖negPart hk y‖ ^ 2 - 2 * ε - r ^ 2 ≤ 0 := by nlinarith only [hy₁]
    have hτsub : Real.smoothTransition
        ((‖negPart hk y‖ ^ 2 - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) - 1 ≤ 0 := by
      linarith [hτ]
    have hmul : 0 ≤ (‖negPart hk y‖ ^ 2 - 2 * ε - r ^ 2) *
        (Real.smoothTransition ((‖negPart hk y‖ ^ 2 - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) - 1) :=
      mul_nonneg_of_nonpos_of_nonpos hcoef hτsub
    nlinarith only [hmul]
  nlinarith only [hy₂, hs]

theorem modelAttachedRegion_upperBelt_eq_lower {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (y : MorseModel n)
    (hy : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2) :
    y ∈ modelAttachedRegion hk ε r δ ↔ ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
  dsimp [modelAttachedRegion]
  rw [smoothCap_upper hδ0 hy]

theorem modelAttachedStretch_equiv {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    (∀ y : MorseModel n,
        morseNormalForm hk c y ≤ c + r ^ 2 / 2 →
          modelAttachedStretch hk ε r δ y ∈ modelAttachedRegion hk ε r δ) ∧
    (∀ y : MorseModel n,
        y ∈ modelAttachedRegion hk ε r δ →
          morseNormalForm hk c (modelAttachedUnstretch hk ε r δ y) ≤ c + r ^ 2 / 2) ∧
    (∀ y : MorseModel n,
        morseNormalForm hk c y ≤ c + r ^ 2 / 2 →
          modelAttachedUnstretch hk ε r δ (modelAttachedStretch hk ε r δ y) = y) ∧
    (∀ y : MorseModel n,
        y ∈ modelAttachedRegion hk ε r δ →
          modelAttachedStretch hk ε r δ (modelAttachedUnstretch hk ε r δ y) = y) ∧
    ContDiff ℝ (⊤ : ℕ∞) (modelAttachedStretch hk ε r δ) ∧
    ContDiff ℝ (⊤ : ℕ∞) (modelAttachedUnstretch hk ε r δ) := by
  constructor
  · intro y hy
    have hle : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
      have hf : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
        exact morseNormalForm_split hk c y
      nlinarith only [hy, hf]
    exact modelAttachedStretch_mem hk ε r δ hδ0 hδr hr y hle
  constructor
  · intro y hy
    have hnorm : ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 :=
      modelAttachedUnstretch_mem hk ε r δ hδ0 hδr y hy
    have hf : morseNormalForm hk c (modelAttachedUnstretch hk ε r δ y) =
        c + (1 / 2) * (‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 -
          ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2) :=
      morseNormalForm_split hk c (modelAttachedUnstretch hk ε r δ y)
    have hneg : ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 = ‖negPart hk y‖ ^ 2 :=
      modelAttachedUnstretch_negPart_norm_sq hk ε r δ y
    rw [hf, hneg]
    nlinarith only [hnorm]
  constructor
  · intro y hy
    exact modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr y
  constructor
  · intro y hy
    exact modelAttachedStretch_unstretch hk ε r δ hδ0 hδr hr y
  constructor
  · exact contDiff_modelAttachedStretch hk ε r δ hδ0 hδr hr
  · exact contDiff_modelAttachedUnstretch hk ε r δ hδ0 hδr hr

theorem modelAttachedFunction_stretch_boundary {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (y : MorseModel n)
    (hy : morseNormalForm hk c y = c + r ^ 2 / 2) :
    modelAttachedFunction hk c ε r δ (modelAttachedStretch hk ε r δ y) = c := by
  have hle : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    have hf : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
      exact morseNormalForm_split hk c y
    nlinarith only [hy, hf]
  have hmain : (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
        ‖posPart hk y‖ ^ 2 = smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    have hpos : 0 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
    have hratio : (‖posPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2) = 1 := by
      have hf : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
        exact morseNormalForm_split hk c y
      have hmain' : ‖posPart hk y‖ ^ 2 = ‖negPart hk y‖ ^ 2 + r ^ 2 := by
        nlinarith only [hy, hf]
      field_simp [ne_of_gt hpos]
      nlinarith only [hmain']
    have hmain'' : ‖posPart hk y‖ ^ 2 = ‖negPart hk y‖ ^ 2 + r ^ 2 := by
      have hf : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
        exact morseNormalForm_split hk c y
      nlinarith only [hy, hf]
    calc
      (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
          ‖posPart hk y‖ ^ 2
          = (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
              (‖negPart hk y‖ ^ 2 + r ^ 2) := by rw [hmain'']
      _ = smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
        field_simp [ne_of_gt hpos]
  have hposSq : ‖posPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 =
      smoothCap ε r δ (‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2) := by
    rw [modelAttachedStretch_posPart_norm_sq hk ε r δ hδ0 hδr y]
    rw [modelAttachedStretch_negPart_norm_sq hk ε r δ y]
    exact hmain
  have hnegSq : ‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := modelAttachedStretch_negPart_norm_sq hk ε r δ y
  dsimp [modelAttachedFunction]
  rw [hposSq]
  rw [hnegSq]
  ring

theorem modelAttachedFunction_unstretch_boundary {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n)
    (hy : y ∈ modelAttachedRegion hk ε r δ)
    (hb : modelAttachedFunction hk c ε r δ y = c) :
    morseNormalForm hk c (modelAttachedUnstretch hk ε r δ y) = c + r ^ 2 / 2 := by
  have hmem : ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 ≤
      ‖negPart hk y‖ ^ 2 + r ^ 2 := modelAttachedUnstretch_mem hk ε r δ hδ0 hδr y hy
  have hposSq : ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 =
      ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
        ‖posPart hk y‖ ^ 2 := modelAttachedUnstretch_posPart_norm_sq hk ε r δ hδ0 hδr y
  have hnegSq : ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := modelAttachedUnstretch_negPart_norm_sq hk ε r δ y
  have hcap : smoothCap ε r δ (‖negPart hk y‖ ^ 2) > 0 :=
    smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
  have hmain : ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
        ‖posPart hk y‖ ^ 2 = ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    have hf : modelAttachedFunction hk c ε r δ y = c + (1 / 2) *
        (‖posPart hk y‖ ^ 2 - smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := rfl
    have hle' : ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      dsimp [modelAttachedRegion] at hy
      exact hy
    have hmain'' : ‖posPart hk y‖ ^ 2 = smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      nlinarith only [hb, hf, hle']
    calc
      ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
          ‖posPart hk y‖ ^ 2
          = ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
              smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by rw [hmain'']
      _ = ‖negPart hk y‖ ^ 2 + r ^ 2 := by
        field_simp [ne_of_gt hcap]
  have hf : morseNormalForm hk c (modelAttachedUnstretch hk ε r δ y) =
      c + (1 / 2) * (‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 -
        ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2) :=
    morseNormalForm_split hk c (modelAttachedUnstretch hk ε r δ y)
  rw [hf, hposSq, hnegSq, hmain]
  ring

theorem modelAttachedFunction_stretch_strict {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (y : MorseModel n)
    (hy : morseNormalForm hk c y < c + r ^ 2 / 2) :
    modelAttachedFunction hk c ε r δ (modelAttachedStretch hk ε r δ y) < c := by
  have hle : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    have hf : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
      exact morseNormalForm_split hk c y
    nlinarith only [hy, hf]
  have hmain : (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
        ‖posPart hk y‖ ^ 2 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    have hpos : 0 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      nlinarith only [hr2, sq_nonneg (‖negPart hk y‖ : ℝ)]
    have hcap : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
      smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
    have hratio : (‖posPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2) < 1 := by
      have hf : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
        exact morseNormalForm_split hk c y
      have hmain' : ‖posPart hk y‖ ^ 2 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
        nlinarith only [hy, hf]
      rw [div_lt_iff₀ hpos]
      nlinarith only [hmain']
    have hmul : smoothCap ε r δ (‖negPart hk y‖ ^ 2) * (‖posPart hk y‖ ^ 2 / (‖negPart hk y‖ ^ 2 + r ^ 2)) <
        smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      simpa using (mul_lt_mul_of_pos_left hratio hcap)
    calc
      (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 + r ^ 2)) *
          ‖posPart hk y‖ ^ 2
          = smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
              (‖posPart hk y‖ ^ 2 / (‖negPart hk y‖ ^ 2 + r ^ 2)) := by
            field_simp [ne_of_gt hpos]
      _ < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := hmul
  have hposSq : ‖posPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 <
      smoothCap ε r δ (‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2) := by
    rw [modelAttachedStretch_posPart_norm_sq hk ε r δ hδ0 hδr y]
    rw [modelAttachedStretch_negPart_norm_sq hk ε r δ y]
    exact hmain
  have hnegSq : ‖negPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := modelAttachedStretch_negPart_norm_sq hk ε r δ y
  dsimp [modelAttachedFunction]
  rw [hnegSq]
  have hsub : ‖posPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 -
      smoothCap ε r δ (‖negPart hk y‖ ^ 2) < 0 := by
    have : ‖posPart hk (modelAttachedStretch hk ε r δ y)‖ ^ 2 <
        smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      simpa [hnegSq] using hposSq
    nlinarith
  nlinarith only [hsub]

theorem modelAttachedFunction_unstretch_strict {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n)
    (hy : y ∈ modelAttachedRegion hk ε r δ)
    (hb : modelAttachedFunction hk c ε r δ y < c) :
    morseNormalForm hk c (modelAttachedUnstretch hk ε r δ y) < c + r ^ 2 / 2 := by
  have hmem : ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 ≤
      ‖negPart hk y‖ ^ 2 + r ^ 2 := modelAttachedUnstretch_mem hk ε r δ hδ0 hδr y hy
  have hposSq : ‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 =
      ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
        ‖posPart hk y‖ ^ 2 := modelAttachedUnstretch_posPart_norm_sq hk ε r δ hδ0 hδr y
  have hnegSq : ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 =
      ‖negPart hk y‖ ^ 2 := modelAttachedUnstretch_negPart_norm_sq hk ε r δ y
  have hcap : smoothCap ε r δ (‖negPart hk y‖ ^ 2) > 0 :=
    smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
  have hmain : ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
        ‖posPart hk y‖ ^ 2 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
    have hf : modelAttachedFunction hk c ε r δ y = c + (1 / 2) *
        (‖posPart hk y‖ ^ 2 - smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := rfl
    have hle' : ‖posPart hk y‖ ^ 2 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      nlinarith only [hb, hf]
    have hratio : ‖posPart hk y‖ ^ 2 / smoothCap ε r δ (‖negPart hk y‖ ^ 2) < 1 := by
      rw [div_lt_iff₀ hcap]
      nlinarith only [hle']
    have hden : 0 < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
      nlinarith only [hδ0, hδr, sq_nonneg (‖negPart hk y‖ : ℝ)]
    have hmul : (‖posPart hk y‖ ^ 2 / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
        (‖negPart hk y‖ ^ 2 + r ^ 2) < 1 * (‖negPart hk y‖ ^ 2 + r ^ 2) := by
      exact mul_lt_mul_of_pos_right hratio hden
    calc
      ((‖negPart hk y‖ ^ 2 + r ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
          ‖posPart hk y‖ ^ 2
          = (‖posPart hk y‖ ^ 2 / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) *
              (‖negPart hk y‖ ^ 2 + r ^ 2) := by
            field_simp [ne_of_gt hcap]
      _ < ‖negPart hk y‖ ^ 2 + r ^ 2 := by
        simpa using hmul
  have hf : morseNormalForm hk c (modelAttachedUnstretch hk ε r δ y) =
      c + (1 / 2) * (‖posPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2 -
        ‖negPart hk (modelAttachedUnstretch hk ε r δ y)‖ ^ 2) :=
    morseNormalForm_split hk c (modelAttachedUnstretch hk ε r δ y)
  rw [hf, hposSq, hnegSq]
  nlinarith only [hmain]

theorem fderiv_cap_negPart_zero_direction {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 0 := by
  have hcapDiff : DifferentiableAt ℝ (smoothCap ε r δ) (‖negPart hk y‖ ^ 2) :=
    (smoothCap_contDiff ε r δ).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hinnerDiff : DifferentiableAt ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y :=
    (contDiff_negPart_normSq hk).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hcomp : fderiv ℝ (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) y =
      (fderiv ℝ (smoothCap ε r δ) (‖negPart hk y‖ ^ 2)).comp
        (fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y) :=
    fderiv_comp (x := y) (f := fun y : MorseModel n => ‖negPart hk y‖ ^ 2)
      (g := smoothCap ε r δ) (hg := hcapDiff) (hf := hinnerDiff)
  calc
    fderiv ℝ (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) y
        (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y))
        = ((fderiv ℝ (smoothCap ε r δ) (‖negPart hk y‖ ^ 2)).comp
            (fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y))
            (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) := by
          rw [hcomp]
    _ = 0 := by
          simp [fderiv_negPart_normSq_zero_direction hk y]

theorem fderiv_modelAttachedFunction_direction {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (y : MorseModel n) :
    fderiv ℝ (modelAttachedFunction hk c ε r δ) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = ‖posPart hk y‖ ^ 2 := by
  have hdiffPos : DifferentiableAt ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y :=
    (contDiff_posPart_normSq hk).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hdiffCap : DifferentiableAt ℝ (fun y : MorseModel n =>
      smoothCap ε r δ (‖negPart hk y‖ ^ 2)) y :=
    ((smoothCap_contDiff ε r δ).comp (contDiff_negPart_normSq hk)).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hderiv : fderiv ℝ (modelAttachedFunction hk c ε r δ) y =
      (1 / 2 : ℝ) • (fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y -
        fderiv ℝ (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) y) := by
    unfold modelAttachedFunction
    rw [fderiv_const_add]
    rw [fderiv_const_mul]
    · exact congrArg (fun L : MorseModel n →L[ℝ] ℝ => (1 / 2 : ℝ) • L)
        (fderiv_sub (f := fun y : MorseModel n => ‖posPart hk y‖ ^ 2)
          (g := fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2))
          (hf := hdiffPos) (hg := hdiffCap))
    · exact hdiffPos.sub hdiffCap
  calc
    fderiv ℝ (modelAttachedFunction hk c ε r δ) y
        (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y))
        = ((1 / 2 : ℝ) • (fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y -
            fderiv ℝ (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) y))
            (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) := by
          rw [hderiv]
    _ = ‖posPart hk y‖ ^ 2 := by
          simp [fderiv_posPart_normSq_self hk y, fderiv_cap_negPart_zero_direction hk ε r δ y]

theorem fderiv_modelAttachedFunction_ne_zero {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n)
    (hy : modelAttachedFunction hk c ε r δ y = c) :
    fderiv ℝ (modelAttachedFunction hk c ε r δ) y ≠ 0 := by
  have hpos : 0 < ‖posPart hk y‖ ^ 2 := by
    have hcap : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
      smoothCap_pos (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hδ0 hδr
    have hmain : ‖posPart hk y‖ ^ 2 = smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      have hf : modelAttachedFunction hk c ε r δ y = c + (1 / 2) *
          (‖posPart hk y‖ ^ 2 - smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := rfl
      nlinarith only [hy, hf]
    rw [hmain]
    exact hcap
  intro h
  have hw : fderiv ℝ (modelAttachedFunction hk c ε r δ) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 0 := by
    exact congrArg (fun L : MorseModel n →L[ℝ] ℝ =>
      L (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y))) h
  rw [fderiv_modelAttachedFunction_direction hk c ε r δ y] at hw
  nlinarith only [hw, hpos]

/-! ## Rounding the sharp union -/

noncomputable def modelSharpUnionBound (ε r : ℝ) (t : ℝ) : ℝ :=
  max (r ^ 2) (t - 2 * ε)

noncomputable def modelSharpUnionRound {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) /
        modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2))) • posPart hk y)

theorem modelSharpUnionRound_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) (y : MorseModel n) :
    negPart hk (modelSharpUnionRound hk ε r δ y) = negPart hk y := by
  dsimp [modelSharpUnionRound]
  rw [negPart_recombine]

theorem morseNorm_lt_of_mem_attached_negPart_lt {n k : ℕ} (hk : k ≤ n) (ε r δ R : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < R / 2)
    (hRpos : 0 < R) {y : MorseModel n} (hy : y ∈ modelAttachedRegion hk ε r δ)
    (hneg : ‖negPart hk y‖ < R / 2) :
    morseNorm n y < R := by
  have ht : ‖negPart hk y‖ ^ 2 < (R / 2) ^ 2 := by
    have habs : |‖negPart hk y‖| < |R / 2| := by
      rw [abs_of_nonneg (norm_nonneg (negPart hk y)), abs_of_nonneg (by nlinarith only [hRpos] : 0 ≤ R / 2)]
      exact hneg
    exact sq_lt_sq.mpr habs
  have hle1 : r ^ 2 ≤ (R / 2) ^ 2 := by
    have h1 : 2 * ε + 2 * r ^ 2 < (R / 2) ^ 2 := by
      have hsc : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (R / 2) ^ 2 := by
        have habs : |Real.sqrt (2 * ε + 2 * r ^ 2)| < |R / 2| := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [abs_of_nonneg (div_nonneg (le_of_lt hRpos) (by norm_num))]
          exact hεr'
        exact sq_lt_sq.mpr habs
      simpa [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + 2 * r ^ 2)] using hsc
    nlinarith only [h1, hε, sq_nonneg r]
  have hsc : smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤ (R / 2) ^ 2 := by
    exact le_trans (smoothCap_le_max hε hδ0) (max_le hle1 (le_of_lt ht))
  have hpos : ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    dsimp [modelAttachedRegion] at hy
    exact hy
  have hnorm : morseNorm n y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
    calc
      morseNorm n y ^ 2 = morseNorm n (recombine hk (negPart hk y) (posPart hk y)) ^ 2 := by
        rw [recombine_decompose hk y]
      _ = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)
  have hsq : morseNorm n y ^ 2 < (R / 2) ^ 2 + (R / 2) ^ 2 := by
    nlinarith only [hnorm, hpos, hsc, ht]
  have hsq' : morseNorm n y ^ 2 < R ^ 2 := by nlinarith only [hsq, hRpos]
  have habs := sq_lt_sq.mp hsq'
  rwa [abs_of_nonneg (norm_nonneg (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))),
    abs_of_nonneg (le_of_lt hRpos)] at habs

noncomputable def modelSharpUnionUnround {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((Real.sqrt (modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) /
        smoothCap ε r δ (‖negPart hk y‖ ^ 2))) • posPart hk y)

theorem modelSharpUnionUnround_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ) (y : MorseModel n) :
    negPart hk (modelSharpUnionUnround hk ε r δ y) = negPart hk y := by
  dsimp [modelSharpUnionUnround]
  rw [negPart_recombine]

theorem modelSharpUnionBound_pos {ε r t : ℝ} (hr : r ≠ 0) : 0 < modelSharpUnionBound ε r t := by
  dsimp [modelSharpUnionBound]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hr) (le_max_left (r ^ 2) (t - 2 * ε))

theorem modelSharpUnionRound_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n) :
    ‖posPart hk (modelSharpUnionRound hk ε r δ y)‖ ^ 2 =
      smoothCap ε r δ (‖negPart hk y‖ ^ 2) / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) *
        ‖posPart hk y‖ ^ 2 := by
  dsimp [modelSharpUnionRound]
  rw [posPart_recombine]
  rw [norm_smul]
  rw [Real.norm_eq_abs]
  have hsc : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ0 hδr
  have hB : 0 < modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) :=
    modelSharpUnionBound_pos (hr := by
      intro h
      rw [h] at hδr
      nlinarith only [hδ0, hδr])
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  rw [Real.sq_sqrt (by positivity : 0 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) /
    modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2))]

theorem modelSharpUnionUnround_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (y : MorseModel n) :
    ‖posPart hk (modelSharpUnionUnround hk ε r δ y)‖ ^ 2 =
      modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
        ‖posPart hk y‖ ^ 2 := by
  dsimp [modelSharpUnionUnround]
  rw [posPart_recombine]
  rw [norm_smul]
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  rw [Real.sq_sqrt (by
    exact div_nonneg (le_of_lt (modelSharpUnionBound_pos (hr := hr)))
      (le_of_lt (smoothCap_pos hδ0 hδr)))]

theorem modelSharpUnionRound_mem_attached {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    {y : MorseModel n} (hy : y ∈ (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel n)) ∪
      modelHandle hk ε r) :
    modelSharpUnionRound hk ε r δ y ∈ modelAttachedRegion hk ε r δ := by
  dsimp [modelAttachedRegion]
  rw [modelSharpUnionRound_posPart_norm_sq hk ε r δ hδ0 hδr y]
  dsimp [modelSharpUnionRound]
  rw [negPart_recombine]
  have hB : ‖posPart hk y‖ ^ 2 ≤ modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
    rcases hy with hl | hh
    · have hf : morseNormalForm hk c y ≤ c - ε := by simpa [sublevel] using hl
      rw [morseNormalForm_split] at hf
      dsimp [modelSharpUnionBound]
      exact le_trans (by nlinarith) (le_max_right (r ^ 2) (‖negPart hk y‖ ^ 2 - 2 * ε))
    · rcases hh with ⟨hp, hn⟩
      dsimp [modelSharpUnionBound]
      exact le_trans hp (le_max_left (r ^ 2) (‖negPart hk y‖ ^ 2 - 2 * ε))
  have hsc_pos : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ0 hδr
  have hB_pos : 0 < modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
    exact modelSharpUnionBound_pos (hr := by
      intro h
      rw [h] at hδr
      nlinarith only [hδ0, hδr])
  have hmain : smoothCap ε r δ (‖negPart hk y‖ ^ 2) / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) *
      ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    have hle' : ‖posPart hk y‖ ^ 2 / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) ≤ 1 :=
      (div_le_one hB_pos).2 hB
    calc
      smoothCap ε r δ (‖negPart hk y‖ ^ 2) / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) *
          ‖posPart hk y‖ ^ 2
          = smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
            (‖posPart hk y‖ ^ 2 / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2)) := by ring
      _ ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hle' (le_of_lt hsc_pos)
      _ = smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by ring
  exact hmain

theorem modelSharpUnionUnround_posPart_le_bound {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    {y : MorseModel n} (hy : y ∈ modelAttachedRegion hk ε r δ) :
    ‖posPart hk (modelSharpUnionUnround hk ε r δ y)‖ ^ 2 ≤
      modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
  rw [modelSharpUnionUnround_posPart_norm_sq hk ε r δ hδ0 hδr
    (by intro h; rw [h] at hδr; nlinarith only [hδ0, hδr]) y]
  dsimp [modelAttachedRegion] at hy
  have hB_pos : 0 < modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
    exact modelSharpUnionBound_pos (hr := by
      intro h
      rw [h] at hδr
      nlinarith only [hδ0, hδr])
  have hsc_pos : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ0 hδr
  have hle' : ‖posPart hk y‖ ^ 2 / smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤ 1 := by
    exact (div_le_one hsc_pos).2 hy
  calc
    modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
        ‖posPart hk y‖ ^ 2
        = modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) *
          (‖posPart hk y‖ ^ 2 / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := by ring
    _ ≤ modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hle' (le_of_lt hB_pos)
    _ = modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by ring

theorem modelSharpUnionUnround_mem_sharpUnion {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    {y : MorseModel n} (hy : y ∈ modelAttachedRegion hk ε r δ) :
    modelSharpUnionUnround hk ε r δ y ∈
      (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel n)) ∪ modelHandle hk ε r := by
  let z : MorseModel n := modelSharpUnionUnround hk ε r δ y
  have hpos_le : ‖posPart hk z‖ ^ 2 ≤ modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
    simpa [z] using modelSharpUnionUnround_posPart_le_bound hk ε r δ hδ0 hδr hy
  have hneg_eq : ‖negPart hk z‖ ^ 2 = ‖negPart hk y‖ ^ 2 := by
    dsimp [z, modelSharpUnionUnround]
    rw [negPart_recombine]
  by_cases hl : z ∈ sublevel (morseNormalForm hk c) (c - ε)
  · exact Or.inl hl
  · right
    constructor
    · change ‖posPart hk z‖ ^ 2 ≤ r ^ 2
      have hposgt : ‖negPart hk y‖ ^ 2 - 2 * ε < ‖posPart hk z‖ ^ 2 := by
        have hmem : ¬ (z ∈ sublevel (morseNormalForm hk c) (c - ε)) := hl
        have hf : ¬ morseNormalForm hk c z ≤ c - ε := by
          intro hh
          exact hmem (by simpa [sublevel] using hh)
        have hnot : c - ε < morseNormalForm hk c z := lt_of_not_ge hf
        rw [morseNormalForm_split] at hnot
        nlinarith
      have hmax : modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) ≠ ‖negPart hk y‖ ^ 2 - 2 * ε := by
        intro hh
        have : ‖posPart hk z‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by simpa [hh] using hpos_le
        nlinarith
      have hnotle : modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) = r ^ 2 := by
        dsimp [modelSharpUnionBound]
        exact max_eq_left (by
          by_contra hh
          have : max (r ^ 2) (‖negPart hk y‖ ^ 2 - 2 * ε) = ‖negPart hk y‖ ^ 2 - 2 * ε :=
            max_eq_right (le_of_lt (lt_of_not_ge hh))
          exact hmax this)
      exact le_trans (by simpa [hnotle] using hpos_le) (le_of_eq hnotle)
    · change ‖negPart hk z‖ ^ 2 ≤ ‖posPart hk z‖ ^ 2 + 2 * ε
      rw [hneg_eq]
      have hnot : c - ε < morseNormalForm hk c z := by
        have hmem : ¬ (z ∈ sublevel (morseNormalForm hk c) (c - ε)) := hl
        have hf : ¬ morseNormalForm hk c z ≤ c - ε := by
          intro hh
          exact hmem (by simpa [sublevel] using hh)
        exact lt_of_not_ge hf
      rw [morseNormalForm_split] at hnot
      have hineq : ‖negPart hk y‖ ^ 2 < ‖posPart hk z‖ ^ 2 + 2 * ε := by
        nlinarith
      exact le_of_lt hineq

theorem sqrt_div_mul_sqrt_rev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  have h1 : 0 ≤ a / b := div_nonneg (le_of_lt ha) (le_of_lt hb)
  rw [← Real.sqrt_mul h1]
  have hprod : (a / b) * (b / a) = 1 := by field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [hprod, Real.sqrt_one]

theorem modelSharpUnionRound_unround {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) {z : MorseModel n} :
    modelSharpUnionRound hk ε r δ (modelSharpUnionUnround hk ε r δ z) = z := by
  let t : ℝ := ‖negPart hk z‖ ^ 2
  let sc : ℝ := smoothCap ε r δ t
  let B : ℝ := modelSharpUnionBound ε r t
  have hsc : 0 < sc := by
    dsimp [sc, t]
    exact smoothCap_pos hδ0 hδr
  have hB : 0 < B := by
    dsimp [B, t]
    exact modelSharpUnionBound_pos (hr := by
      intro h
      rw [h] at hδr
      nlinarith only [hδ0, hδr])
  calc
    modelSharpUnionRound hk ε r δ (modelSharpUnionUnround hk ε r δ z)
        = recombine hk (negPart hk z) (posPart hk z) := by
          dsimp [modelSharpUnionRound, modelSharpUnionUnround, sc, B, t]
          rw [negPart_recombine, posPart_recombine]
          congr 1
          rw [smul_smul]
          rw [sqrt_div_mul_sqrt_rev hsc hB]
          simp
    _ = z := recombine_decompose hk z

theorem modelSharpUnionUnround_round {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) {y : MorseModel n} :
    modelSharpUnionUnround hk ε r δ (modelSharpUnionRound hk ε r δ y) = y := by
  let t : ℝ := ‖negPart hk y‖ ^ 2
  let sc : ℝ := smoothCap ε r δ t
  let B : ℝ := modelSharpUnionBound ε r t
  have hsc : 0 < sc := by
    dsimp [sc, t]
    exact smoothCap_pos hδ0 hδr
  have hB : 0 < B := by
    dsimp [B, t]
    exact modelSharpUnionBound_pos (hr := by
      intro h
      rw [h] at hδr
      nlinarith only [hδ0, hδr])
  calc
    modelSharpUnionUnround hk ε r δ (modelSharpUnionRound hk ε r δ y)
        = recombine hk (negPart hk y) (posPart hk y) := by
          dsimp [modelSharpUnionUnround, modelSharpUnionRound, sc, B, t]
          rw [negPart_recombine, posPart_recombine]
          congr 1
          rw [smul_smul]
          rw [sqrt_div_mul_sqrt_rev hB hsc]
          simp
    _ = y := recombine_decompose hk y

theorem modelSharpUnionRound_eq_self_of_negPart_large {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ)
    {y : MorseModel n} (ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2) :
    modelSharpUnionRound hk ε r δ y = y := by
  have hsc : smoothCap ε r δ (‖negPart hk y‖ ^ 2) = ‖negPart hk y‖ ^ 2 - 2 * ε := by
    exact smoothCap_upper hδ0 ht
  have hB : modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) = ‖negPart hk y‖ ^ 2 - 2 * ε := by
    dsimp [modelSharpUnionBound]
    exact max_eq_right (by nlinarith only [ht, hδ0])
  calc
    modelSharpUnionRound hk ε r δ y = recombine hk (negPart hk y) (posPart hk y) := by
      dsimp [modelSharpUnionRound]
      rw [hsc, hB]
      congr 1
      have hne : ‖negPart hk y‖ ^ 2 - 2 * ε ≠ 0 := by nlinarith only [ht, hδ0]
      have hratio : (‖negPart hk y‖ ^ 2 - 2 * ε) / (‖negPart hk y‖ ^ 2 - 2 * ε) = 1 := by
        field_simp [hne]
      rw [hratio, Real.sqrt_one]
      simp
    _ = y := recombine_decompose hk y

theorem modelSharpUnionUnround_eq_self_of_negPart_large {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ)
    {y : MorseModel n} (ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2) :
    modelSharpUnionUnround hk ε r δ y = y := by
  have hsc : smoothCap ε r δ (‖negPart hk y‖ ^ 2) = ‖negPart hk y‖ ^ 2 - 2 * ε := by
    exact smoothCap_upper hδ0 ht
  have hB : modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) = ‖negPart hk y‖ ^ 2 - 2 * ε := by
    dsimp [modelSharpUnionBound]
    exact max_eq_right (by nlinarith only [ht, hδ0])
  calc
    modelSharpUnionUnround hk ε r δ y = recombine hk (negPart hk y) (posPart hk y) := by
      dsimp [modelSharpUnionUnround]
      rw [hsc, hB]
      congr 1
      have hne : ‖negPart hk y‖ ^ 2 - 2 * ε ≠ 0 := by nlinarith only [ht, hδ0]
      have hratio : (‖negPart hk y‖ ^ 2 - 2 * ε) / (‖negPart hk y‖ ^ 2 - 2 * ε) = 1 := by
        field_simp [hne]
      rw [hratio, Real.sqrt_one]
      simp
    _ = y := recombine_decompose hk y

theorem modelSharpUnionRound_eq_self_of_deep {n k : ℕ} (hk : k ≤ n) (c ε r δ η : ℝ)
    (hδ0 : 0 < δ)
    {y : MorseModel n} (hη : r ^ 2 + δ ≤ 2 * η)
    (hy : morseNormalForm hk c y ≤ c - ε - η) :
    modelSharpUnionRound hk ε r δ y = y := by
  have ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
    rw [morseNormalForm_split] at hy
    have h : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε - 2 * η := by nlinarith
    nlinarith only [h, hη]
  exact modelSharpUnionRound_eq_self_of_negPart_large hk ε r δ hδ0 ht

theorem modelSharpUnionUnround_eq_self_of_deep {n k : ℕ} (hk : k ≤ n) (c ε r δ η : ℝ)
    (hδ0 : 0 < δ)
    {y : MorseModel n} (hη : r ^ 2 + δ ≤ 2 * η)
    (hy : morseNormalForm hk c y ≤ c - ε - η) :
    modelSharpUnionUnround hk ε r δ y = y := by
  have ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
    rw [morseNormalForm_split] at hy
    have h : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε - 2 * η := by nlinarith
    nlinarith only [h, hη]
  exact modelSharpUnionUnround_eq_self_of_negPart_large hk ε r δ hδ0 ht

theorem modelSharpUnionRound_morseNorm_le {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (y : MorseModel n) :
    morseNorm n (modelSharpUnionRound hk ε r δ y) ≤ morseNorm n y := by
  have hsq : morseNorm n (modelSharpUnionRound hk ε r δ y) ^ 2 ≤ morseNorm n y ^ 2 := by
    dsimp [modelSharpUnionRound]
    rw [morseNorm_recombine_sq hk (negPart hk y)
      (Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2)) •
        posPart hk y)]
    have hnorm_y : morseNorm n y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
      rw [← recombine_decompose hk y]
      rw [morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)]
      simp [negPart_recombine, posPart_recombine]
    rw [hnorm_y]
    have hsc_le : smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤ modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
      dsimp [modelSharpUnionBound]
      by_cases hle : ‖negPart hk y‖ ^ 2 - 2 * ε ≤ r ^ 2
      · have hmax : max (r ^ 2) (‖negPart hk y‖ ^ 2 - 2 * ε) = r ^ 2 := max_eq_left hle
        rw [hmax]
        dsimp [smoothCap]
        have hst0 : 0 ≤ Real.smoothTransition ((‖negPart hk y‖ ^ 2 - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
          Real.smoothTransition.nonneg _
        nlinarith
      · have hmax : max (r ^ 2) (‖negPart hk y‖ ^ 2 - 2 * ε) = ‖negPart hk y‖ ^ 2 - 2 * ε :=
          max_eq_right (le_of_not_ge hle)
        rw [hmax]
        dsimp [smoothCap]
        have hst1 : Real.smoothTransition ((‖negPart hk y‖ ^ 2 - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ 1 :=
          Real.smoothTransition.le_one _
        nlinarith
    have hsq1 : ‖Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2)) •
        posPart hk y‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow]
      rw [Real.sq_sqrt (by
        have hBpos : 0 < modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
          exact modelSharpUnionBound_pos (hr := by
            intro h
            rw [h] at hδr
            nlinarith only [hδ0, hδr])
        exact div_nonneg (le_of_lt (smoothCap_pos hδ0 hδr)) (le_of_lt hBpos))]
      have hle' : smoothCap ε r δ (‖negPart hk y‖ ^ 2) / modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) ≤ 1 := by
        exact (div_le_one (by
          exact modelSharpUnionBound_pos (hr := by
            intro h
            rw [h] at hδr
            nlinarith only [hδ0, hδr]))).2 hsc_le
      nlinarith only [hle', sq_nonneg (smoothCap ε r δ (‖negPart hk y‖ ^ 2) /
        modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2))]
    nlinarith only [hsq1]
  have habs : |morseNorm n (modelSharpUnionRound hk ε r δ y)| ≤ |morseNorm n y| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

theorem modelSharpUnionUnround_norm_sq_le {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    {y : MorseModel n} (hy : y ∈ modelAttachedRegion hk ε r δ) :
    morseNorm n (modelSharpUnionUnround hk ε r δ y) ^ 2 ≤
      ‖negPart hk y‖ ^ 2 + modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
  dsimp [modelSharpUnionUnround]
  rw [morseNorm_recombine_sq hk (negPart hk y)
    (Real.sqrt (modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) •
      posPart hk y)]
  rw [norm_smul]
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  rw [Real.sq_sqrt (by
    have hsc : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ0 hδr
    have hB : 0 < modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) :=
      modelSharpUnionBound_pos hr
    exact div_nonneg (le_of_lt hB) (le_of_lt hsc))]
  have hle : ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    dsimp [modelAttachedRegion] at hy
    exact hy
  have hmain : modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
      ‖posPart hk y‖ ^ 2 ≤ modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by
    have hsc : 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_pos hδ0 hδr
    have hB : 0 < modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := modelSharpUnionBound_pos hr
    have hle' : ‖posPart hk y‖ ^ 2 / smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤ 1 :=
      (div_le_one hsc).2 hle
    calc
      modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) / smoothCap ε r δ (‖negPart hk y‖ ^ 2) *
          ‖posPart hk y‖ ^ 2
          = modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) *
            (‖posPart hk y‖ ^ 2 / smoothCap ε r δ (‖negPart hk y‖ ^ 2)) := by ring
      _ ≤ modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hle' (le_of_lt hB)
      _ = modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := by ring
  nlinarith

theorem continuous_modelSharpUnionRound {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    Continuous (modelSharpUnionRound hk ε r δ) := by
  let hlfun : MorseModel n → ℝ := fun y =>
    Real.sqrt (smoothCap ε r δ (‖negPart hk y‖ ^ 2) /
      modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2))
  have hl : Continuous hlfun := by
    have hsc : Continuous (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
      (smoothCap_contDiff ε r δ).continuous.comp ((continuous_norm.comp (continuous_negPart hk)).pow 2)
    have hB : Continuous (fun y : MorseModel n => modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2)) :=
      (continuous_const.max
        (((continuous_norm.comp (continuous_negPart hk)).pow 2).sub continuous_const))
    have hBpos : ∀ y : MorseModel n, 0 < modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) := fun y =>
      modelSharpUnionBound_pos (hr := by
        intro h
        rw [h] at hδr
        nlinarith only [hδ0, hδr])
    exact (Real.continuous_sqrt.comp (hsc.div hB (fun y => ne_of_gt (hBpos y)))).congr
      (fun _ => rfl)
  have hpair : Continuous (fun y : MorseModel n =>
      (negPart hk y, hlfun y • posPart hk y)) :=
    (continuous_negPart hk).prodMk (hl.smul (continuous_posPart hk))
  have hmain : Continuous (fun y : MorseModel n =>
      recombine hk (negPart hk y) (hlfun y • posPart hk y)) :=
    (continuous_recombine hk).comp hpair
  refine hmain.congr ?_
  intro y
  rfl

theorem continuous_modelSharpUnionUnround {n k : ℕ} (hk : k ≤ n) (ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    Continuous (modelSharpUnionUnround hk ε r δ) := by
  let hmfun : MorseModel n → ℝ := fun y =>
    Real.sqrt (modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) /
      smoothCap ε r δ (‖negPart hk y‖ ^ 2))
  have hm : Continuous hmfun := by
    have hsc : Continuous (fun y : MorseModel n => smoothCap ε r δ (‖negPart hk y‖ ^ 2)) :=
      (smoothCap_contDiff ε r δ).continuous.comp ((continuous_norm.comp (continuous_negPart hk)).pow 2)
    have hB : Continuous (fun y : MorseModel n => modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2)) :=
      (continuous_const.max
        (((continuous_norm.comp (continuous_negPart hk)).pow 2).sub continuous_const))
    have hscpos : ∀ y : MorseModel n, 0 < smoothCap ε r δ (‖negPart hk y‖ ^ 2) := fun y =>
      smoothCap_pos hδ0 hδr
    exact (Real.continuous_sqrt.comp (hB.div hsc (fun y => ne_of_gt (hscpos y)))).congr
      (fun _ => rfl)
  have hpair : Continuous (fun y : MorseModel n =>
      (negPart hk y, hmfun y • posPart hk y)) :=
    (continuous_negPart hk).prodMk (hm.smul (continuous_posPart hk))
  have hmain : Continuous (fun y : MorseModel n =>
      recombine hk (negPart hk y) (hmfun y • posPart hk y)) :=
    (continuous_recombine hk).comp hpair
  refine hmain.congr ?_
  intro y
  rfl

noncomputable def modelSharpUnionRoundingHomeo {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    {y : MorseModel n // y ∈ (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel n)) ∪
      modelHandle hk ε r} ≃ₜ
      {y : MorseModel n // y ∈ modelAttachedRegion hk ε r δ} where
  toFun := fun y => ⟨modelSharpUnionRound hk ε r δ y.1,
    modelSharpUnionRound_mem_attached hk c ε r δ hδ0 hδr y.2⟩
  invFun := fun z => ⟨modelSharpUnionUnround hk ε r δ z.1,
    modelSharpUnionUnround_mem_sharpUnion hk c ε r δ hδ0 hδr z.2⟩
  left_inv := by
    intro z
    apply Subtype.ext
    change modelSharpUnionUnround hk ε r δ (modelSharpUnionRound hk ε r δ z.1) = z.1
    exact modelSharpUnionUnround_round hk ε r δ hδ0 hδr (y := z.1)
  right_inv := by
    intro y
    apply Subtype.ext
    change modelSharpUnionRound hk ε r δ (modelSharpUnionUnround hk ε r δ y.1) = y.1
    exact modelSharpUnionRound_unround hk ε r δ hδ0 hδr (z := y.1)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_modelSharpUnionRound hk ε r δ hδ0 hδr).comp continuous_subtype_val) (by
      intro y
      exact modelSharpUnionRound_mem_attached hk c ε r δ hδ0 hδr y.2)
  continuous_invFun := Continuous.subtype_mk
    ((continuous_modelSharpUnionUnround hk ε r δ hδ0 hδr).comp continuous_subtype_val) (by
      intro z
      exact modelSharpUnionUnround_mem_sharpUnion hk c ε r δ hδ0 hδr z.2)

noncomputable def modelAttachedRegionEquivUpper {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    {y : MorseModel n // y ∈ modelAttachedRegion hk ε r δ} ≃ₜ
      {y : MorseModel n // morseNormalForm hk c y ≤ c + r ^ 2 / 2} where
  toFun := fun y => ⟨modelAttachedUnstretch hk ε r δ y.1,
    (modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.1 y.1 y.2⟩
  invFun := fun z => ⟨modelAttachedStretch hk ε r δ z.1,
    (modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 z.1 z.2⟩
  left_inv := by
    intro y
    apply Subtype.ext
    exact (modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.2.2.1 y.1 y.2
  right_inv := by
    intro z
    apply Subtype.ext
    exact (modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.2.1 z.1 z.2
  continuous_toFun := Continuous.subtype_mk
    ((modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.2.2.2.2.continuous.comp
      continuous_subtype_val) (by
        intro y
        exact (modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.1 y.1 y.2)
  continuous_invFun := Continuous.subtype_mk
    ((modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.2.2.2.1.continuous.comp
      continuous_subtype_val) (by
        intro z
        exact (modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 z.1 z.2)

noncomputable def modelSharpUnionToUpperHomeo {n k : ℕ} (hk : k ≤ n) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    {y : MorseModel n // y ∈ (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel n)) ∪
      modelHandle hk ε r} ≃ₜ
      {y : MorseModel n // morseNormalForm hk c y ≤ c + r ^ 2 / 2} :=
  (modelSharpUnionRoundingHomeo hk c ε r δ hδ0 hδr).trans
    (modelAttachedRegionEquivUpper hk c ε r δ hδ0 hδr (by
      intro h
      rw [h] at hδr
      nlinarith only [hδ0, hδr]))

end CellAttachment

end
end DifferentialGeometry.Topology.Morse
