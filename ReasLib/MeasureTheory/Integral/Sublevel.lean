/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import ReasLib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Negative moments from sublevel growth

If u ≥ 1 and its sublevel sets grow at most like V R^d, the negative
moment of order p > d is bounded by V p / (p - d). This applies to
arbitrary measures, including counting measure on an uncountable set.
The lower integral estimate also applies to nonmeasurable functions.
-/

public section

open Set Filter Real MeasureTheory.Measure
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f u : X → ℝ}
  {p d : ℝ} {V : ℝ≥0∞}

/-- The upper half of the layer-cake formula requires no measurability. -/
theorem lintegral_rpow_le_lintegral_meas_le_mul (μ : Measure X)
    (hf : ∀ x, 0 ≤ f x) (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ≤
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  obtain ⟨g, hg, hgf, he⟩ := exists_measurable_le_lintegral_eq μ
    (fun x => ENNReal.ofReal (f x ^ p))
  let h (x : X) := (g x).toReal ^ p⁻¹
  have hpow (x : X) : h x ^ p = (g x).toReal := by
    unfold h
    rw [← Real.rpow_mul ENNReal.toReal_nonneg,
      inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hh (x : X) : h x ≤ f x := by
    apply (Real.rpow_le_rpow_iff (by unfold h; positivity) (hf x) hp).mp
    rw [hpow]
    simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg (hf x) p)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgf x)
  have hmeas : Measurable h := hg.ennreal_toReal.pow_const _
  have heq (x : X) : g x = ENNReal.ofReal (h x ^ p) := by
    rw [hpow, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgf x))]
  rw [he, show g = fun x => ENNReal.ofReal (h x ^ p) from funext heq,
    lintegral_rpow_eq_lintegral_meas_le_mul μ
      (Eventually.of_forall (fun x => Real.rpow_nonneg ENNReal.toReal_nonneg _)) hmeas.aemeasurable hp]
  exact mul_le_mul' le_rfl (lintegral_mono fun t =>
    mul_le_mul' (measure_mono fun x hx => le_trans hx (hh x)) le_rfl)

/-- A weak power tail on the unit interval controls all higher moments. -/
theorem lintegral_rpow_le_of_measure_ge (hf : ∀ x, f x ∈ Icc 0 1)
    (hd : 0 ≤ d) (hp : d < p)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, μ {x | t ≤ f x} ≤ V * ENNReal.ofReal (t ^ (-d))) :
    (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ≤ V * ENNReal.ofReal (p / (p - d)) := by
  have hp0 := hd.trans_lt hp
  have hgap := sub_pos.mpr hp
  let ν : Measure Unit := V • Measure.dirac ()
  have hmass : (∫⁻ _ : Unit, ENNReal.ofReal ((1 : ℝ) ^ (p - d)) ∂ν) = V := by
    simp [ν]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul (f := fun _ => (1 : ℝ)) ν
    (Eventually.of_forall fun _ => zero_le_one) aemeasurable_const hgap] at hmass
  refine (lintegral_rpow_le_lintegral_meas_le_mul μ (fun x => (hf x).1) hp0).trans ?_
  rw [← hmass, ENNReal.ofReal_div_of_pos hgap, mul_comm _ (_ / _), ← mul_assoc,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hgap).ne' ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := ht
  by_cases ht1 : t ≤ 1
  · simp only [ht1, Set.ofPred_true, ν, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    refine (mul_le_mul' (h t ⟨ht, ht1⟩) le_rfl).trans_eq ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht0]
    congr 3
    ring
  · have hempty : {x | t ≤ f x} = ∅ := Set.eq_empty_of_forall_notMem
      fun x hx => ht1 (le_trans hx (hf x).2)
    simp [hempty]

/-- Negative moments from polynomial sublevel growth, with no hypothesis on μ or V. -/
theorem lintegral_rpow_neg_le_of_sublevel (hu : ∀ x, 1 ≤ u x) (hd : 0 ≤ d) (hp : d < p)
    (h : ∀ R ≥ 1, μ {x | u x ≤ R} ≤ V * ENNReal.ofReal (R ^ d)) :
    (∫⁻ x, ENNReal.ofReal (u x ^ (-p)) ∂μ) ≤ V * ENNReal.ofReal (p / (p - d)) := by
  simp_rw [Real.rpow_neg_eq_inv_rpow]
  have hu0 (x) := zero_lt_one.trans_le (hu x)
  refine lintegral_rpow_le_of_measure_ge (fun x =>
    ⟨(inv_pos.mpr (hu0 x)).le, inv_le_one_of_one_le₀ (hu x)⟩) hd hp ?_
  intro t ht
  simp_rw [le_inv_comm₀ ht.1 (hu0 _)]
  rw [Real.rpow_neg_eq_inv_rpow]
  exact h t⁻¹ ((one_le_inv₀ ht.1).mpr ht.2)

/-- Integrability and a quantitative estimate with the same growth constant. -/
theorem integral_rpow_neg_le_of_sublevel (hu : ∀ x, 1 ≤ u x) (hm : AEMeasurable u μ)
    (hd : 0 ≤ d) (hp : d < p) (hV : V ≠ ⊤)
    (h : ∀ R ≥ 1, μ {x | u x ≤ R} ≤ V * ENNReal.ofReal (R ^ d)) :
    Integrable (fun x => u x ^ (-p)) μ ∧
      (∫ x, u x ^ (-p) ∂μ) ≤ V.toReal * (p / (p - d)) := by
  have hbound := lintegral_rpow_neg_le_of_sublevel hu hd hp h
  have hfin := ENNReal.mul_ne_top hV (ENNReal.ofReal_ne_top (r := p / (p - d)))
  have hf : AEStronglyMeasurable (fun x => u x ^ (-p)) μ :=
    (hm.pow_const _).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun x => u x ^ (-p) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (zero_le_one.trans (hu x)) _
  refine ⟨⟨hf, (hasFiniteIntegral_iff_ofReal hnn).mpr (hbound.trans_lt hfin.lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hf]
  have hratio := div_nonneg (hd.trans hp.le) (sub_nonneg.mpr hp.le)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio] using ENNReal.toReal_mono hfin hbound

variable {I : Type*} {w : I → ℝ} {K : ℝ}

/-- On an arbitrary index set, sublevel counting controls the full Dirichlet series. -/
theorem tsum_rpow_neg_le_of_encard_le (hw : ∀ i, 1 ≤ w i) (hd : 0 ≤ d)
    (hp : d < p) (hK : 0 ≤ K)
    (h : ∀ R ≥ 1, ({i | w i ≤ R}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (K * R ^ d)) :
    Summable (fun i => w i ^ (-p)) ∧ (∑' i, w i ^ (-p)) ≤ K * (p / (p - d)) := by
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have hm : Measurable w := fun _ _ => trivial
  obtain ⟨hi, hle⟩ := integral_rpow_neg_le_of_sublevel
    (μ := count) (V := ENNReal.ofReal K) hw hm.aemeasurable hd hp ENNReal.ofReal_ne_top (by
      intro R hR
      rw [count_apply (by trivial), ← ENNReal.ofReal_mul hK]
      exact h R hR)
  refine ⟨(integrable_count_iff.mp hi).of_norm, ?_⟩
  simpa [count, integral_sum_measure hi, ENNReal.toReal_ofReal hK] using hle

/-- Close the sublevels in a counting estimate by continuity from the right. -/
theorem card_sublevel_le_of_card_lt (hfin : ∀ R : ℝ, {i | w i < R}.Finite)
    (h : ∀ R > 1, (Nat.card {i | w i < R} : ℝ) ≤ K * R ^ d) {R : ℝ} (hR : 1 ≤ R) :
    ({i | w i ≤ R}.ncard : ℝ) ≤ K * R ^ d := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] R) (𝓝 R) := nhdsWithin_le_nhds
  refine ge_of_tendsto ((tendsto_const_nhds (x := K)).mul
    (ht.rpow_const (Or.inl (zero_lt_one.trans_le hR).ne'))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : R < r := hr
  have h' := h r (hR.trans_lt hr')
  rw [Nat.card_coe_set_eq] at h'
  exact le_trans (Nat.cast_le.mpr
    (Set.ncard_le_ncard (fun _ hi => lt_of_le_of_lt hi hr') (hfin r))) h'

private theorem finite_sublevel (hfin : ∀ R : ℝ, {i | w i < R}.Finite)
    (R : ℝ) : {i | w i ≤ R}.Finite :=
  (hfin (R + 1)).subset fun i hi => lt_of_le_of_lt (show w i ≤ R from hi) (by linarith : R < R + 1)

/-- A counting bound gives an injective enumeration ordered by weight with
the exact lower growth constant, allowing arbitrary multiplicities. -/
theorem exists_injective_nat_of_card_lt (hw : ∀ i, 1 ≤ w i) (hd : 0 < d)
    (hK : 0 < K) (hfin : ∀ R : ℝ, {i | w i < R}.Finite)
    (h : ∀ R > 1, (Nat.card {i | w i < R} : ℝ) ≤ K * R ^ d) :
    ∃ φ : I → ℕ, Function.Injective φ ∧ (∀ i j, w i < w j → φ i < φ j) ∧
      ∀ i, K ^ (-(1 / d)) * ((φ i : ℝ) + 1) ^ (1 / d) ≤ w i := by
  obtain ⟨φ, hinj, hstrict, hrank⟩ := Set.exists_injective_nat_lt_ncard_sublevel w
    (fun i => finite_sublevel hfin (w i))
  refine ⟨φ, hinj, hstrict, fun i => ?_⟩
  rw [one_div, Real.rpow_neg hK.le, inv_mul_le_iff₀ (by positivity),
    ← show (K * w i ^ d) ^ d⁻¹ = K ^ d⁻¹ * w i by
      rw [Real.mul_rpow hK.le (Real.rpow_nonneg (zero_le_one.trans (hw i)) _),
        ← Real.rpow_mul (zero_le_one.trans (hw i)), mul_inv_cancel₀ hd.ne', Real.rpow_one]]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  refine le_trans ?_ (card_sublevel_le_of_card_lt hfin h (hw i))
  exact_mod_cast Nat.succ_le_of_lt (hrank i)

/-- A strictly truncated spectral counting estimate suffices. No slack in K
is lost when passing to closed sublevels. -/
theorem tsum_rpow_neg_le_of_card_lt (hw : ∀ i, 1 ≤ w i) (hd : 0 ≤ d)
    (hp : d < p) (hK : 0 ≤ K) (hfin : ∀ R : ℝ, {i | w i < R}.Finite)
    (h : ∀ R > 1, (Nat.card {i | w i < R} : ℝ) ≤ K * R ^ d) :
    Summable (fun i => w i ^ (-p)) ∧ (∑' i, w i ^ (-p)) ≤ K * (p / (p - d)) := by
  apply tsum_rpow_neg_le_of_encard_le hw hd hp hK
  intro R hR
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (card_sublevel_le_of_card_lt hfin h hR))
  rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, (finite_sublevel hfin R).cast_ncard_eq]

/-- Vanishing sublevel mass at infinity forces the whole measure to vanish. -/
theorem measure_eq_zero_of_sublevel_tendsto_zero {B : ℝ → ℝ≥0∞}
    (hB : Tendsto B atTop (𝓝 0)) (h : ∀ᶠ R in atTop, μ {x | u x ≤ R} ≤ B R) :
    μ = 0 := by
  have he : (univ : Set X) = ⋃ n : ℕ, {x | u x ≤ n} := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨_, Nat.le_ceil _⟩
  rw [← Measure.measure_univ_eq_zero, he]
  refine measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (ge_of_tendsto hB ?_)
  filter_upwards [h, eventually_ge_atTop (n : ℝ)] with R hR hn
  exact le_trans (measure_mono fun _ hx => le_trans hx hn) hR

/-- Exponential decay against exponential volume growth. The case of negative
growth, where the measure must vanish, is allowed. -/
theorem lintegral_exp_neg_mul_le_of_exponential_sublevel (hu : ∀ x, 0 ≤ u x)
    (hp : d < p) (hV : V ≠ ⊤)
    (h : ∀ R ≥ 0, μ {x | u x ≤ R} ≤ V * ENNReal.ofReal (Real.exp (d * R))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-p * u x)) ∂μ) ≤ V * ENNReal.ofReal (p / (p - d)) := by
  rcases le_or_gt 0 d with hd | hd
  · have he (x) : Real.exp (-p * u x) = Real.exp (u x) ^ (-p) := by
      rw [mul_comm, Real.exp_mul]
    simp_rw [he]
    refine lintegral_rpow_neg_le_of_sublevel (fun x => Real.one_le_exp (hu x)) hd hp ?_
    intro R hR
    have hR0 := zero_lt_one.trans_le hR
    have hsub : {x | Real.exp (u x) ≤ R} ⊆ {x | u x ≤ Real.log R} := by
      intro x hx
      exact Real.exp_le_exp.mp ((show Real.exp (u x) ≤ R from hx).trans_eq
        (Real.exp_log hR0).symm)
    refine ((measure_mono hsub).trans (h _ (Real.log_nonneg hR))).trans_eq ?_
    rw [mul_comm d, Real.exp_mul, Real.exp_log hR0]
  · have hlim : Tendsto (fun R => V * ENNReal.ofReal (Real.exp (d * R))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := V)
        (ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg hd))) (Or.inr hV)
    have hz := measure_eq_zero_of_sublevel_tendsto_zero (u := u) (μ := μ)
      hlim ((eventually_ge_atTop 0).mono h)
    simp [hz]

/-- Exponential weights on metric spaces with a volume bound outside a fixed
positive radius. Neither properness nor compatibility with the Borel sets is required. -/
theorem lintegral_exp_neg_mul_dist_le_of_exponential_ball_growth
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] (μ : Measure Y) (q : Y)
    {r : ℝ} (hr : 0 < r) (hV : V ≠ ⊤) (hp : d < p)
    (h : ∀ R ≥ r, μ (Metric.ball q R) ≤ V * ENNReal.ofReal (Real.exp (d * R))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-p * dist q x)) ∂μ) ≤
      V * ENNReal.ofReal (Real.exp (d * r)) * ENNReal.ofReal (p / (p - d)) := by
  refine lintegral_exp_neg_mul_le_of_exponential_sublevel (fun _ => dist_nonneg) hp
    (ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top) ?_
  intro R hR
  have hs : {x | dist q x ≤ R} ⊆ Metric.ball q (r + R) := by
    intro x hx
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_le_of_lt hx (lt_add_of_pos_left _ hr)
  refine ((measure_mono hs).trans (h _ (le_add_of_nonneg_right hR))).trans_eq ?_
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end MeasureTheory
