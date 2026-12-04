/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Measure.DiracProba
public import ReasLib.MeasureTheory.Function.Affine
public import ReasLib.MeasureTheory.Measure.CharacteristicFunction.Convergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import ReasLib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of types for real probability laws

Suppose two sequences of real probability laws converge weakly to
non-Dirac limits and each law in the second sequence is a positive affine
image of the corresponding law in the first. The second limiting law is
a positive affine image of the first. The proof bounds the shifts and
keeps the scales in a compact interval away from zero before passing to
a subsequence.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- The characteristic function of an affine pushforward on `ℝ`
splits into the scaled characteristic function and the translation phase. -/
private lemma charFun_map_affine_eq
    (σ : ProbabilityMeasure ℝ) (a d t : ℝ) :
    charFun ((map σ (measurable_affineMap a d).aemeasurable : ProbabilityMeasure ℝ) : Measure ℝ) t =
      charFun (σ : Measure ℝ) (a * t) *
        Complex.exp ((((d * t : ℝ) : ℂ) * Complex.I)) := by
  -- factor the affine map into a scaling followed by a translation, then apply the
  -- standard characteristic-function transport lemmas for those two pieces.
  rw [ProbabilityMeasure.toMeasure_map]
  have hcomp :
      Measure.map (fun x : ℝ ↦ a * x + d) (σ : Measure ℝ) =
        Measure.map (fun x : ℝ ↦ x + d) (Measure.map (fun x : ℝ ↦ a * x) (σ : Measure ℝ)) := by
    rw [show (fun x : ℝ ↦ a * x + d) = (fun x : ℝ ↦ x + d) ∘ fun x : ℝ ↦ a * x from rfl,
      ← Measure.map_map]
    all_goals fun_prop
  rw [hcomp, MeasureTheory.charFun_map_add_const, MeasureTheory.charFun_map_mul,
    Real.inner_apply]

/-- If an affine image `τ = map σ (x ↦ c * x + d)` has nonzero slope,
then `σ` is recovered by pushing `τ` forward along the inverse affine map. -/
lemma eq_map_inverse_affine_of_eq_map_affine
    {σ τ : ProbabilityMeasure ℝ} {c d : ℝ} (hc : c ≠ 0)
    (h : τ = map σ (measurable_affineMap c d).aemeasurable) :
    σ = map τ (measurable_affineMap c⁻¹ (-(c⁻¹ * d))).aemeasurable := by
  -- rewrite `τ` by the given affine factorization, then compose with the explicit
  -- inverse affine map and simplify the composite to `id`.
  rw [h]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_affineMap c⁻¹ (-(c⁻¹ * d))) (measurable_affineMap c d)]
  have hcomp :
      ((fun x : ℝ ↦ c⁻¹ * x + -(c⁻¹ * d)) ∘ fun x : ℝ ↦ c * x + d) = id := by
    funext x
    change c⁻¹ * (c * x + d) + -(c⁻¹ * d) = x
    field_simp [hc]
    ring
  rw [hcomp]
  simp

/-- Reindexing a `ℕ+`-sequence along `Nat.succPNat` preserves its
`atTop` limit. -/
private theorem tendsto_pnat_atTop_iff_succPNat {β : Type*} [TopologicalSpace β]
    {f : ℕ+ → β} {l : Filter β} :
    Tendsto f atTop l ↔ Tendsto (fun n : ℕ ↦ f (Nat.succPNat n)) atTop l := by
  constructor
  · intro hf
    -- compose the `ℕ+`-indexed limit with the order isomorphism `ℕ ≃o ℕ+`.
    exact hf.comp OrderIso.pnatIsoNat.symm.tendsto_atTop
  · intro hf
    -- compose the shifted sequence with `PNat.natPred` to recover the original
    -- `ℕ+` indexing.
    have hcomp := hf.comp OrderIso.pnatIsoNat.tendsto_atTop
    convert hcomp using 1
    ext n
    simp [OrderIso.pnatIsoNat_apply]

/-- The nat-indexed affine-pushforward weak-continuity argument reduces
to compact-uniform convergence of characteristic functions on one bounded frequency interval. -/
private lemma tendsto_map_affine_nat
    {ηs : ℕ → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}
    {c d : ℕ → ℝ} {cLim dLim B : ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hc : Tendsto c atTop (𝓝 cLim))
    (hd : Tendsto d atTop (𝓝 dLim))
    (hBound : ∀ n : ℕ, |c n| ≤ B) :
    Tendsto (fun n : ℕ ↦ map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
      atTop (𝓝 (map η (measurable_affineMap cLim dLim).aemeasurable)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 ?_
  intro t
  let K : Set ℝ := Set.Icc (-(B * |t|)) (B * |t|)
  have hK : IsCompact K := isCompact_Icc
  have huni :
      TendstoUniformlyOn (fun n s ↦ charFun (ηs n : Measure ℝ) s)
        (charFun (η : Measure ℝ)) atTop K :=
    charFun_tendstoUniformlyOn_of_tendsto_real hηs K hK
  have hmem : ∀ n, c n * t ∈ K := by
    intro n
    change -(B * |t|) ≤ c n * t ∧ c n * t ≤ B * |t|
    have hmul : |c n * t| ≤ B * |t| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hBound n) (abs_nonneg t)
    exact abs_le.mp hmul
  have hct : Tendsto (fun n ↦ c n * t) atTop (𝓝 (cLim * t)) :=
    hc.mul_const t
  have hctWithin : Tendsto (fun n ↦ c n * t) atTop (𝓝[K] (cLim * t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hct, Filter.Eventually.of_forall hmem⟩
  have hchar :
      Tendsto (fun n ↦ charFun (ηs n : Measure ℝ) (c n * t)) atTop
        (𝓝 (charFun (η : Measure ℝ) (cLim * t))) :=
    huni.tendsto_comp
      (MeasureTheory.continuous_charFun (μ := (η : Measure ℝ))).continuousAt.continuousWithinAt
      hctWithin
  have hdt : Tendsto (fun n ↦ d n * t) atTop (𝓝 (dLim * t)) :=
    hd.mul_const t
  have hphaseArg :
      Tendsto (fun n ↦ (((d n * t : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 ((((dLim * t : ℝ) : ℂ) * Complex.I))) := by
    have hrealToComplex :
        Tendsto (fun n ↦ ((d n * t : ℝ) : ℂ)) atTop (𝓝 ((dLim * t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hdt
    exact hrealToComplex.mul_const Complex.I
  have hphase :
      Tendsto (fun n ↦ Complex.exp ((((d n * t : ℝ) : ℂ) * Complex.I))) atTop
        (𝓝 (Complex.exp ((((dLim * t : ℝ) : ℂ) * Complex.I)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hphaseArg
  -- after the moving-frequency convergence is established, the affine
  -- characteristic-function identity reduces the target to a product of the transported
  -- characteristic function and the convergent translation phase.
  convert hchar.mul hphase using 1
  · funext n
    rw [charFun_map_affine_eq]
  · rw [charFun_map_affine_eq]

/-- Weak convergence is stable under affine pushforwards whose slopes
stay in a fixed compact interval and whose coefficients converge. -/
lemma tendsto_map_affine_of_tendsto
    {ηs : ℕ+ → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}
    {c d : ℕ+ → ℝ} {cLim dLim B : ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hc : Tendsto c atTop (𝓝 cLim))
    (hd : Tendsto d atTop (𝓝 dLim))
    (hBound : ∀ n : ℕ+, |c n| ≤ B) :
    Tendsto (fun n : ℕ+ ↦ map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
      atTop (𝓝 (map η (measurable_affineMap cLim dLim).aemeasurable)) := by
  rw [tendsto_pnat_atTop_iff_succPNat] at hηs hc hd ⊢
  exact tendsto_map_affine_nat
    (ηs := fun n : ℕ ↦ ηs (Nat.succPNat n))
    (c := fun n : ℕ ↦ c (Nat.succPNat n))
    (d := fun n : ℕ ↦ d (Nat.succPNat n))
    hηs hc hd (fun n ↦ hBound (Nat.succPNat n))

/-- A weakly convergent sequence of real probability laws eventually
puts mass greater than `3 / 4` on one fixed bounded open interval. -/
lemma eventually_mass_Ioo_gt_three_quarters
    {σs : ℕ+ → ProbabilityMeasure ℝ} {σ : ProbabilityMeasure ℝ}
    (hσs : Tendsto σs atTop (𝓝 σ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ+ in atTop,
      ((3 : ENNReal) / 4) <
        ((σs n : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ioo (-R) R) := by
  have hthreeQuarter_lt_univ : ((3 : ENNReal) / 4) < ((σ : Measure ℝ) Set.univ) := by
    -- the limit law is a probability measure, so the whole space has mass `1`.
    rw [show ((σ : Measure ℝ) Set.univ) = (1 : ENNReal) by simp]
    rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
    norm_num
  obtain ⟨K, -, hK_compact, hK_mass⟩ :=
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).exists_lt_isCompact_of_ne_top
      (by simp) hthreeQuarter_lt_univ
  rcases hK_compact.bddBelow with ⟨l, hl⟩
  rcases hK_compact.bddAbove with ⟨u, hu⟩
  let R : ℝ := max |u| |l| + 1
  have hR_pos : 0 < R := by
    -- enlarge the compact support window by one unit to get an open interval.
    dsimp [R]
    positivity
  have hK_subset : K ⊆ Set.Ioo (-R) R := by
    intro x hxK
    have hlx : l ≤ x := hl hxK
    have hxu : x ≤ u := hu hxK
    have hux : x ≤ |u| := le_trans hxu (le_abs_self u)
    have hlx' : -|l| ≤ x := le_trans (neg_abs_le l) hlx
    constructor
    · change -(max |u| |l| + 1) < x
      have hmax : -max |u| |l| ≤ x := by
        have hneg : -max |u| |l| ≤ -|l| := by
          gcongr
          exact le_max_right |u| |l|
        exact le_trans hneg hlx'
      linarith
    · change x < max |u| |l| + 1
      have hmax : x ≤ max |u| |l| := le_trans hux (le_max_left |u| |l|)
      linarith
  have hR_mass : ((3 : ENNReal) / 4) < ((σ : Measure ℝ) (Set.Ioo (-R) R)) := by
    -- the chosen open interval contains the compact set with mass already
    -- exceeding `3/4`.
    exact lt_of_lt_of_le hK_mass (measure_mono hK_subset)
  have hliminf :
      ((σ : Measure ℝ) (Set.Ioo (-R) R)) ≤
        Filter.liminf (fun n : ℕ+ ↦ ((σs n : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ioo (-R) R))
          atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hσs isOpen_Ioo
  have hEventual :
      ∀ᶠ n : ℕ+ in atTop,
        ((3 : ENNReal) / 4) < ((σs n : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ioo (-R) R) := by
    -- Portmanteau upgrades the limit's `> 3/4` mass on this open interval to an
    -- eventual lower bound along the approximating sequence.
    apply Filter.eventually_lt_of_lt_liminf (hu := by isBoundedDefault)
    exact lt_of_lt_of_le hR_mass hliminf
  exact ⟨R, hR_pos, hEventual⟩

/-- If the affine shift dominates the target radius plus the scaled
source radius, then no point from `(-R, R)` can be mapped into `(-S, S)`. -/
lemma preimage_Ioo_subset_compl_of_large_shift
    {c d M R S : ℝ} (hc_nonneg : 0 ≤ c) (hc_le : c ≤ M) (_hR_nonneg : 0 ≤ R)
    (_hS_nonneg : 0 ≤ S)
    (hd_large : S + M * R < |d|) :
    (fun x : ℝ ↦ c * x + d) ⁻¹' Set.Ioo (-S) S ⊆ (Set.Ioo (-R) R)ᶜ := by
  intro x hx
  rw [Set.mem_compl_iff, Set.mem_Ioo]
  rintro ⟨hx_left, hx_right⟩
  have hx_abs : |x| < R := by
    -- rewrite membership in `(-R, R)` as an absolute-value bound.
    rw [abs_lt]
    constructor <;> linarith
  have himage_abs : |c * x + d| < S := by
    -- the image-point assumption is the analogous bound in the target interval.
    simpa [abs_lt] using hx
  have hM_nonneg : 0 ≤ M := le_trans hc_nonneg hc_le
  have hcx : |c * x| ≤ M * R := by
    -- bound the affine linear part using the scale upper bound and `|x| < R`.
    calc
      |c * x| = |c| * |x| := by rw [abs_mul]
      _ = c * |x| := by rw [abs_of_nonneg hc_nonneg]
      _ ≤ M * |x| := mul_le_mul_of_nonneg_right hc_le (abs_nonneg x)
      _ ≤ M * R := mul_le_mul_of_nonneg_left (le_of_lt hx_abs) hM_nonneg
  have hd_small : |d| < S + M * R := by
    -- the triangle inequality shows that a point landing in `(-S, S)` forces the
    -- shift size to be at most the target radius plus the scaled source radius.
    have hd_le : |d| ≤ |c * x + d| + |c * x| := by
      calc
        |d| = |(c * x + d) + (-(c * x))| := by ring_nf
        _ ≤ |c * x + d| + |-(c * x)| := abs_add_le _ _
        _ = |c * x + d| + |c * x| := by simp
    exact lt_of_le_of_lt hd_le (add_lt_add_of_lt_of_le himage_abs hcx)
  exact not_lt_of_ge (le_of_lt hd_small) hd_large

/-- If the source puts more than `3/4` of its mass on `(-R, R)` and a
large shift keeps the affine image of `(-R, R)` outside `(-S, S)`, then the target mass of
`(-S, S)` is strictly below `1 / 4`. -/
lemma mass_Ioo_lt_quarter_of_large_shift
    {η ξ : ProbabilityMeasure ℝ} {c d M R S : ℝ}
    (hmap : ξ = map η (measurable_affineMap c d).aemeasurable)
    (hc_nonneg : 0 ≤ c) (hc_le : c ≤ M) (hR_nonneg : 0 ≤ R) (hS_nonneg : 0 ≤ S)
    (hd_large : S + M * R < |d|)
    (hη_mass : ((3 : ENNReal) / 4) < ((η : Measure ℝ) (Set.Ioo (-R) R))) :
    ((ξ : Measure ℝ) (Set.Ioo (-S) S)) < (1 : ENNReal) / 4 := by
  -- rewrite the target interval mass through the affine pushforward and compare
  -- its preimage with the complement of the high-mass source interval.
  rw [hmap, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply (measurable_affineMap c d) measurableSet_Ioo]
  have hsubset :
      (fun x : ℝ ↦ c * x + d) ⁻¹' Set.Ioo (-S) S ⊆ (Set.Ioo (-R) R)ᶜ :=
    preimage_Ioo_subset_compl_of_large_shift hc_nonneg hc_le hR_nonneg hS_nonneg hd_large
  have hle :
      ((η : Measure ℝ) ((fun x : ℝ ↦ c * x + d) ⁻¹' Set.Ioo (-S) S)) ≤
        ((η : Measure ℝ) ((Set.Ioo (-R) R)ᶜ)) :=
    measure_mono hsubset
  have hcompl_lt : ((η : Measure ℝ) ((Set.Ioo (-R) R)ᶜ)) < (1 : ENNReal) / 4 := by
    -- a probability law with more than `3/4` mass on an interval has less than
    -- `1/4` mass on its measurable complement.
    by_contra hnot
    have hquarter_le : (1 : ENNReal) / 4 ≤ ((η : Measure ℝ) ((Set.Ioo (-R) R)ᶜ)) :=
      not_lt.mp hnot
    have hgt :
        (1 : ENNReal) <
          ((η : Measure ℝ) (Set.Ioo (-R) R)) + ((η : Measure ℝ) ((Set.Ioo (-R) R)ᶜ)) := by
      have hsum : ((3 : ENNReal) / 4) + ((1 : ENNReal) / 4) = 1 := by
        rw [← ENNReal.add_div]
        norm_num
        rw [ENNReal.div_self]
        · norm_num
        · simp
      calc
        (1 : ENNReal) = ((3 : ENNReal) / 4) + ((1 : ENNReal) / 4) := by
          simpa using hsum.symm
        _ < ((η : Measure ℝ) (Set.Ioo (-R) R)) + ((η : Measure ℝ) ((Set.Ioo (-R) R)ᶜ)) :=
          ENNReal.add_lt_add_of_lt_of_le (by finiteness) hη_mass hquarter_le
    have hone :
        ((η : Measure ℝ) (Set.Ioo (-R) R)) + ((η : Measure ℝ) ((Set.Ioo (-R) R)ᶜ)) =
          (1 : ENNReal) := by
      simpa using
        (measure_add_measure_compl (μ := (η : Measure ℝ)) (s := Set.Ioo (-R) R) measurableSet_Ioo)
    have : (1 : ENNReal) < 1 := by
      have hgt' :
          (1 : ENNReal) <
            ((η : Measure ℝ) (Set.Ioo (-R) R)) + ((η : Measure ℝ) ((Set.Ioo (-R) R)ᶜ)) := hgt
      rw [hone] at hgt'
      exact hgt'
    exact (lt_irrefl (1 : ENNReal)) this
  exact lt_of_le_of_lt hle hcompl_lt

/-- Once the affine scales are eventually bounded above, weak
convergence forces the affine shifts to stay eventually bounded as well. -/
lemma eventually_abs_shift_le_of_tendsto
    {ηs ξs : ℕ+ → ProbabilityMeasure ℝ} {η ξ : ProbabilityMeasure ℝ}
    {c d : ℕ+ → ℝ} {M : ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hξs : Tendsto ξs atTop (𝓝 ξ))
    (hfac : ∀ n : ℕ+, ξs n = map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
    (hc_pos : ∀ n : ℕ+, 0 < c n)
    (hScale : ∀ᶠ n : ℕ+ in atTop, c n ≤ M) :
    ∃ D : ℝ, ∀ᶠ n : ℕ+ in atTop, |d n| ≤ D := by
  obtain ⟨R, hR_pos, hη_mass⟩ := eventually_mass_Ioo_gt_three_quarters hηs
  obtain ⟨S, hS_pos, hξ_mass⟩ := eventually_mass_Ioo_gt_three_quarters hξs
  refine ⟨S + M * R, ?_⟩
  -- if the shifts were frequently larger than the target radius plus the scaled
  -- source radius, the affine image would miss most of the target interval, contradicting the
  -- eventual `> 3/4` target mass there.
  by_contra hD
  have hfreq :
      ∃ᶠ n : ℕ+ in atTop, S + M * R < |d n| := by
    by_contra hnot
    have hEventuallyNot : ∀ᶠ n : ℕ+ in atTop, ¬ S + M * R < |d n| :=
      Filter.not_frequently.mp hnot
    exact hD (by simpa [not_lt] using hEventuallyNot)
  have hbad :
      ∃ᶠ n : ℕ+ in atTop,
        S + M * R < |d n| ∧
          ((3 : ENNReal) / 4) < ((ηs n : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ioo (-R) R) ∧
          ((3 : ENNReal) / 4) < ((ξs n : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ioo (-S) S) ∧
          c n ≤ M := by
    refine (hfreq.and_eventually (hη_mass.and (hξ_mass.and hScale))).mono ?_
    intro n hn
    rcases hn with ⟨hdn, hηn, hξn, hc_le⟩
    exact ⟨hdn, hηn, hξn, hc_le⟩
  rcases hbad.exists with ⟨n, hdn, hηn, hξn, hc_le⟩
  have hsmall :
      (((ξs n : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ioo (-S) S)) < (1 : ENNReal) / 4 :=
    mass_Ioo_lt_quarter_of_large_shift
      (η := ηs n) (ξ := ξs n) (c := c n) (d := d n) (M := M) (R := R) (S := S)
      (hmap := hfac n) (hc_nonneg := (hc_pos n).le) (hc_le := hc_le) (hR_nonneg := hR_pos.le)
      (hS_nonneg := hS_pos.le) (hd_large := hdn) (hη_mass := hηn)
  have hImpossible : ¬ (((3 : ENNReal) / 4) < (1 : ENNReal) / 4) := by
    have hquarter : ((1 : ENNReal) / 4) ≤ ((3 : ENNReal) / 4) := by
      calc
        (1 : ENNReal) / 4 ≤ (1 : ENNReal) / 4 + (2 : ENNReal) / 4 := by
          exact le_add_of_nonneg_right (by positivity)
        _ = (3 : ENNReal) / 4 := by
          rw [← ENNReal.add_div]
          norm_num
    exact not_lt_of_ge hquarter
  exact hImpossible (lt_trans hξn hsmall)

/-- If the affine scales converge to `0`, then every fixed-frequency
characteristic-function norm of the affine images converges to `1`. -/
lemma tendsto_norm_charFun_of_scale_tendsto_zero
    {ηs ξs : ℕ → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}
    {c d : ℕ → ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hfac : ∀ n, ξs n = map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
    (hc0 : Tendsto c atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ ‖charFun (ξs n : Measure ℝ) t‖) atTop (𝓝 1) := by
  let K : Set ℝ := Set.Icc (-|t|) |t|
  have hK : IsCompact K := isCompact_Icc
  have huni :
      TendstoUniformlyOn (fun n s ↦ charFun (ηs n : Measure ℝ) s)
        (charFun (η : Measure ℝ)) atTop K :=
    charFun_tendstoUniformlyOn_of_tendsto_real hηs K hK
  have hsmall : ∀ᶠ n in atTop, c n ∈ Set.Ioo (-1 : ℝ) 1 :=
    hc0 (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1))
  have hmem : ∀ᶠ n in atTop, c n * t ∈ K := by
    filter_upwards [hsmall] with n hn
    change -|t| ≤ c n * t ∧ c n * t ≤ |t|
    have habs : |c n| < 1 := abs_lt.mpr hn
    have hmul : |c n * t| ≤ |t| := by
      rw [abs_mul]
      simpa [mul_comm] using
        (mul_le_of_le_one_right (abs_nonneg t) (le_of_lt habs) : |t| * |c n| ≤ |t|)
    exact abs_le.mp hmul
  have hct : Tendsto (fun n ↦ c n * t) atTop (𝓝 (0 * t)) :=
    hc0.mul_const t
  have hctWithin : Tendsto (fun n ↦ c n * t) atTop (𝓝[K] (0 * t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hct, hmem⟩
  have hchar :
      Tendsto (fun n ↦ charFun (ηs n : Measure ℝ) (c n * t)) atTop
        (𝓝 (charFun (η : Measure ℝ) (0 * t))) :=
    huni.tendsto_comp
      (MeasureTheory.continuous_charFun (μ := (η : Measure ℝ))).continuousAt.continuousWithinAt
      hctWithin
  have hnorm :
      Tendsto (fun n ↦ ‖charFun (ηs n : Measure ℝ) (c n * t)‖) atTop (𝓝 1) := by
    simpa using hchar.norm
  -- take norms in the affine characteristic-function identity to remove the
  -- translation phase, whose complex exponential has norm `1`.
  convert hnorm using 1
  ext n
  rw [hfac n, charFun_map_affine_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- If the affine scales converge to `0`, every weak limit of the
affine images is a Dirac mass. -/
lemma eq_diracProba_of_scale_tendsto_zero
    {ηs ξs : ℕ → ProbabilityMeasure ℝ} {η ξ : ProbabilityMeasure ℝ}
    {c d : ℕ → ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hξs : Tendsto ξs atTop (𝓝 ξ))
    (hfac : ∀ n, ξs n = map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
    (hc0 : Tendsto c atTop (𝓝 0)) :
    ∃ x : ℝ, ξ = diracProba x := by
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_antitone : Antitone fun k ↦ |t k| := by
    intro m n hmn
    -- the reciprocal test sequence decreases monotonically to `0`.
    simp only [t]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
      (Nat.one_div_le_one_div (α := ℝ) hmn)
  have ht_zero : Tendsto (fun k ↦ |t k|) atTop (𝓝 0) := by
    -- the same reciprocal sequence tends to `0`.
    have hone :
        Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun k : ℕ ↦ t k) atTop (𝓝 (0 : ℝ)) := by
      simpa [t] using hone
    convert ht using 1
    ext k
    have hk : 0 ≤ t k := by
      dsimp [t]
      positivity
    exact abs_of_nonneg hk
  have ht_nonzero : ∀ k, t k ≠ 0 := by
    intro k
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [t, hk]
  have hξ_char := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hξs
  have hφ_unit : ∀ k, ‖charFun (ξ : Measure ℝ) (t k)‖ = 1 := by
    intro k
    have hlimitNorm :
        Tendsto (fun n ↦ ‖charFun (ξs n : Measure ℝ) (t k)‖) atTop
          (𝓝 ‖charFun (ξ : Measure ℝ) (t k)‖) :=
      (hξ_char (t k)).norm
    have hnormOne :
        Tendsto (fun n ↦ ‖charFun (ξs n : Measure ℝ) (t k)‖) atTop (𝓝 1) :=
      tendsto_norm_charFun_of_scale_tendsto_zero hηs hfac hc0 (t k)
    exact tendsto_nhds_unique hlimitNorm hnormOne
  obtain ⟨x, hx⟩ :=
    Measure.eq_dirac_of_norm_charFun_eq_one_along_zero ht_antitone ht_zero ht_nonzero hφ_unit
  refine ⟨x, ?_⟩
  -- upgrade the measure-level Dirac conclusion to the probability-measure owner.
  apply ProbabilityMeasure.toMeasure_injective
  simpa [MeasureTheory.diracProba] using hx

/-- If the target weak limit is non-Dirac, then nat-indexed affine
scales cannot drift to `0` along a subsequence. -/
private lemma eventually_scale_ge_of_nonDirac_target
    {ηs ξs : ℕ → ProbabilityMeasure ℝ} {η ξ : ProbabilityMeasure ℝ}
    {c d : ℕ → ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hξs : Tendsto ξs atTop (𝓝 ξ))
    (hfac : ∀ n, ξs n = map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
    (hc_pos : ∀ n, 0 < c n)
    (hξ_nontrivial : ∀ x : ℝ, ξ ≠ diracProba x) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ n in atTop, m ≤ c n := by
  by_contra hbound
  have hfreq :
      ∀ m : ℕ, ∃ᶠ n in atTop, c n < 1 / ((m : ℝ) + 1) := by
    intro m
    have hm_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hnot_event :
        ¬ ∀ᶠ n in atTop, 1 / ((m : ℝ) + 1) ≤ c n := by
      intro hm_event
      exact hbound ⟨1 / ((m : ℝ) + 1), hm_pos, hm_event⟩
    -- if no positive eventual lower bound exists, then every reciprocal threshold
    -- `1 / (m + 1)` is violated frequently.
    simpa [not_le] using Filter.not_eventually.1 hnot_event
  obtain ⟨φ, hφ_mono, hφ_small⟩ := Filter.extraction_forall_of_frequently hfreq
  have hcφ_zero : Tendsto (fun m ↦ c (φ m)) atTop (𝓝 0) := by
    -- the extracted subsequence is squeezed between `0` and the reciprocal test
    -- sequence, so its scales converge to `0`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · intro m
      exact (hc_pos (φ m)).le
    · intro m
      exact le_of_lt (hφ_small m)
  have hη_sub : Tendsto (fun m ↦ ηs (φ m)) atTop (𝓝 η) :=
    hηs.comp hφ_mono.tendsto_atTop
  have hξ_sub : Tendsto (fun m ↦ ξs (φ m)) atTop (𝓝 ξ) :=
    hξs.comp hφ_mono.tendsto_atTop
  obtain ⟨x, hx⟩ :=
    eq_diracProba_of_scale_tendsto_zero
      (ηs := fun m ↦ ηs (φ m))
      (ξs := fun m ↦ ξs (φ m))
      (c := fun m ↦ c (φ m))
      (d := fun m ↦ d (φ m))
      hη_sub hξ_sub (fun m ↦ hfac (φ m)) hcφ_zero
  exact hξ_nontrivial x hx

/-- If the source weak limit is non-Dirac, then nat-indexed affine
scales cannot diverge to `+∞` along a subsequence. -/
private lemma eventually_scale_le_of_nonDirac_source
    {ηs ξs : ℕ → ProbabilityMeasure ℝ} {η ξ : ProbabilityMeasure ℝ}
    {c d : ℕ → ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hξs : Tendsto ξs atTop (𝓝 ξ))
    (hfac : ∀ n, ξs n = map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
    (hc_pos : ∀ n, 0 < c n)
    (hη_nontrivial : ∀ x : ℝ, η ≠ diracProba x) :
    ∃ M : ℝ, ∀ᶠ n in atTop, c n ≤ M := by
  have hinvfac :
      ∀ n,
        ηs n =
          map (ξs n) (measurable_affineMap ((c n)⁻¹) (-((c n)⁻¹ * d n))).aemeasurable :=
    fun n ↦ eq_map_inverse_affine_of_eq_map_affine (ne_of_gt (hc_pos n)) (hfac n)
  obtain ⟨m, hm_pos, hm_event⟩ :=
    eventually_scale_ge_of_nonDirac_target
      (ηs := ξs) (ξs := ηs) (η := ξ) (ξ := η)
      (c := fun n ↦ (c n)⁻¹) (d := fun n ↦ -((c n)⁻¹ * d n))
      hξs hηs hinvfac (fun n ↦ inv_pos.mpr (hc_pos n)) hη_nontrivial
  refine ⟨m⁻¹, ?_⟩
  -- apply the lower-bound lemma to the inverse affine factorization and convert
  -- the eventual bound on `(c n)⁻¹` into an eventual upper bound on `c n`.
  filter_upwards [hm_event] with n hn
  have hc_ne : c n ≠ 0 := ne_of_gt (hc_pos n)
  have hmul : m * c n ≤ 1 := by
    calc
      m * c n ≤ (c n)⁻¹ * c n := by
        exact mul_le_mul_of_nonneg_right hn (hc_pos n).le
      _ = 1 := by field_simp [hc_ne]
  have hmul' : c n * m ≤ 1 := by
    simpa [mul_comm] using hmul
  have hle : c n ≤ 1 / m := (le_div_iff₀ hm_pos).2 hmul'
  simpa [one_div] using hle

/-- Non-Dirac weak limits force the affine scales to stay in one
compact positive interval. -/
lemma eventually_scale_mem_Icc_of_tendsto
    {ηs ξs : ℕ+ → ProbabilityMeasure ℝ} {η ξ : ProbabilityMeasure ℝ}
    {c d : ℕ+ → ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hξs : Tendsto ξs atTop (𝓝 ξ))
    (hfac : ∀ n : ℕ+, ξs n = map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
    (hc_pos : ∀ n : ℕ+, 0 < c n)
    (hη_nontrivial : ∀ x : ℝ, η ≠ diracProba x)
    (hξ_nontrivial : ∀ x : ℝ, ξ ≠ diracProba x) :
    ∃ m M : ℝ, 0 < m ∧ ∀ᶠ n in atTop, m ≤ c n ∧ c n ≤ M := by
  have hηs_nat : Tendsto (fun n : ℕ ↦ ηs (Nat.succPNat n)) atTop (𝓝 η) :=
    (tendsto_pnat_atTop_iff_succPNat).1 hηs
  have hξs_nat : Tendsto (fun n : ℕ ↦ ξs (Nat.succPNat n)) atTop (𝓝 ξ) :=
    (tendsto_pnat_atTop_iff_succPNat).1 hξs
  obtain ⟨m, hm_pos, hm_event⟩ :=
    eventually_scale_ge_of_nonDirac_target
      (ηs := fun n : ℕ ↦ ηs (Nat.succPNat n))
      (ξs := fun n : ℕ ↦ ξs (Nat.succPNat n))
      (c := fun n : ℕ ↦ c (Nat.succPNat n))
      (d := fun n : ℕ ↦ d (Nat.succPNat n))
      hηs_nat hξs_nat
      (fun n ↦ hfac (Nat.succPNat n))
      (fun n ↦ hc_pos (Nat.succPNat n))
      hξ_nontrivial
  obtain ⟨M, hM_event⟩ :=
    eventually_scale_le_of_nonDirac_source
      (ηs := fun n : ℕ ↦ ηs (Nat.succPNat n))
      (ξs := fun n : ℕ ↦ ξs (Nat.succPNat n))
      (c := fun n : ℕ ↦ c (Nat.succPNat n))
      (d := fun n : ℕ ↦ d (Nat.succPNat n))
      hηs_nat hξs_nat
      (fun n ↦ hfac (Nat.succPNat n))
      (fun n ↦ hc_pos (Nat.succPNat n))
      hη_nontrivial
  refine ⟨m, M, hm_pos, ?_⟩
  have hnat :
      ∀ᶠ n : ℕ in atTop, m ≤ c (Nat.succPNat n) ∧ c (Nat.succPNat n) ≤ M :=
    (hm_event.and hM_event).mono fun _ hn ↦ ⟨hn.1, hn.2⟩
  -- the `ℕ+` statement is the same eventual bound transported back through the
  -- order isomorphism `ℕ ≃o ℕ+`.
  rw [← OrderIso.pnatIsoNat.symm.map_atTop]
  simpa [OrderIso.pnatIsoNat_symm_apply] using hnat

/-- If two weakly convergent sequences are related by positive affine maps and both limits are
non-Dirac, the target limit is a positive affine image of the source limit. -/
lemma exists_pos_affine_of_tendsto
    {ηs ξs : ℕ+ → ProbabilityMeasure ℝ} {η ξ : ProbabilityMeasure ℝ}
    {c d : ℕ+ → ℝ}
    (hηs : Tendsto ηs atTop (𝓝 η))
    (hξs : Tendsto ξs atTop (𝓝 ξ))
    (hfac : ∀ n : ℕ+, ξs n = map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable)
    (hc_pos : ∀ n : ℕ+, 0 < c n)
    (hη_nontrivial : ∀ x : ℝ, η ≠ diracProba x)
    (hξ_nontrivial : ∀ x : ℝ, ξ ≠ diracProba x) :
    ∃ cLim dLim, 0 < cLim ∧ ξ = map η (measurable_affineMap cLim dLim).aemeasurable := by
  obtain ⟨m, M, hm_pos, hScale⟩ :=
    eventually_scale_mem_Icc_of_tendsto
      (ηs := ηs) (ξs := ξs) (c := c) (d := d)
      hηs hξs hfac hc_pos hη_nontrivial hξ_nontrivial
  obtain ⟨D, hShift⟩ :=
    eventually_abs_shift_le_of_tendsto
      (ηs := ηs) (ξs := ξs) (c := c) (d := d)
      hηs hξs hfac hc_pos (hScale.mono fun _ hn ↦ hn.2)
  have hBox :
      ∀ᶠ n : ℕ+ in atTop, m ≤ c n ∧ c n ≤ M ∧ |d n| ≤ D := by
    -- intersect the eventual scale and shift bounds to get one compact rectangle.
    filter_upwards [hScale, hShift] with n hnScale hnShift
    exact ⟨hnScale.1, hnScale.2, hnShift⟩
  have hBoxNat :
      ∀ᶠ n : ℕ in atTop,
        m ≤ c (Nat.succPNat n) ∧ c (Nat.succPNat n) ≤ M ∧ |d (Nat.succPNat n)| ≤ D :=
    OrderIso.pnatIsoNat.symm.tendsto_atTop.eventually hBox
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hBoxNat
  let K : Set (ℝ × ℝ) := Set.Icc m M ×ˢ Set.Icc (-D) D
  have hKCompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hTailMem : ∀ n : ℕ, (c (Nat.succPNat (N + n)), d (Nat.succPNat (N + n))) ∈ K := by
    intro n
    have hn := hN (N + n) (Nat.le_add_right N n)
    exact ⟨⟨hn.1, hn.2.1⟩, by simpa [Set.mem_Icc, abs_le] using hn.2.2⟩
  obtain ⟨uLim, huLimK, φ, hφmono, hφtendsto⟩ := hKCompact.tendsto_subseq hTailMem
  have hIndexTendsto : Tendsto (fun n : ℕ ↦ N + φ n) atTop atTop := by
    -- the extracted subsequence still tends to infinity after reinstating the tail.
    have h := (tendsto_add_atTop_nat N).comp hφmono.tendsto_atTop
    change Tendsto (fun n : ℕ ↦ φ n + N) atTop atTop at h
    simpa only [Nat.add_comm] using h
  have hηsNat : Tendsto (fun n : ℕ ↦ ηs (Nat.succPNat n)) atTop (𝓝 η) :=
    (tendsto_pnat_atTop_iff_succPNat).1 hηs
  have hξsNat : Tendsto (fun n : ℕ ↦ ξs (Nat.succPNat n)) atTop (𝓝 ξ) :=
    (tendsto_pnat_atTop_iff_succPNat).1 hξs
  have hηSub :
      Tendsto (fun n : ℕ ↦ ηs (Nat.succPNat (N + φ n))) atTop (𝓝 η) := by
    exact hηsNat.comp hIndexTendsto
  have hξSub :
      Tendsto (fun n : ℕ ↦ ξs (Nat.succPNat (N + φ n))) atTop (𝓝 ξ) := by
    exact hξsNat.comp hIndexTendsto
  have hcSub :
      Tendsto (fun n : ℕ ↦ c (Nat.succPNat (N + φ n))) atTop (𝓝 uLim.1) := by
    -- the compact-box subsequence gives convergent scale coefficients.
    exact (continuous_fst.tendsto uLim).comp hφtendsto
  have hdSub :
      Tendsto (fun n : ℕ ↦ d (Nat.succPNat (N + φ n))) atTop (𝓝 uLim.2) := by
    -- the same subsequence gives convergent shift coefficients.
    exact (continuous_snd.tendsto uLim).comp hφtendsto
  have hBoundSub :
      ∀ n : ℕ, |c (Nat.succPNat (N + φ n))| ≤ max |m| |M| := by
    intro n
    exact abs_le_max_abs_abs (hTailMem (φ n)).1.1 (hTailMem (φ n)).1.2
  have hMapSub :
      Tendsto
        (fun n : ℕ ↦ ξs (Nat.succPNat (N + φ n)))
        atTop
        (𝓝 (map η (measurable_affineMap uLim.1 uLim.2).aemeasurable)) := by
    -- once the coefficient subsequence converges inside the compact box, the
    -- affine-image continuity lemma identifies the weak limit of the corresponding affine images.
    convert
      tendsto_map_affine_nat
        (ηs := fun n : ℕ ↦ ηs (Nat.succPNat (N + φ n)))
        (c := fun n : ℕ ↦ c (Nat.succPNat (N + φ n)))
        (d := fun n : ℕ ↦ d (Nat.succPNat (N + φ n)))
        hηSub hcSub hdSub hBoundSub
      using 1
    funext n
    exact hfac (Nat.succPNat (N + φ n))
  have huLim_pos : 0 < uLim.1 := lt_of_lt_of_le hm_pos huLimK.1.1
  refine ⟨uLim.1, uLim.2, huLim_pos, ?_⟩
  -- the same subsequence of affine factorizations converges to both `ξ` and the
  -- affine image of `η`, so uniqueness of limits identifies the two laws.
  exact tendsto_nhds_unique hξSub hMapSub

end MeasureTheory.ProbabilityMeasure
