/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Meromorphic.Residue
public import ReasLib.Analysis.Complex.CauchySeries
import ReasLib.Analysis.Meromorphic.SimplePole
import ReasLib.Topology.Algebra.InfiniteSum.Reciprocal
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Meromorphic sums of simple fractions with positive weights

Convergence at one regular point forces local finiteness. At any other
point one can extract its finite fiber and apply the normal convergence
estimate for a Cauchy series to the remainder. Thus a collision of poles
adds their residues. In particular a pole cannot disappear.

An analytic function agreeing with the sum on a sequence accumulating
inside a connected region can therefore exist only if the region contains
no poles.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology

/-- Analytic continuation for meromorphic functions on punctured germs.
Arbitrary values assigned at poles need not agree. -/
theorem MeromorphicOn.eventuallyEq_nhdsNE_of_frequently_eq
    {f g : ℂ → ℂ} {U : Set ℂ} {x y : ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (he : ∃ᶠ z in 𝓝[≠] x, f z = g z) : f =ᶠ[𝓝[≠] y] g := by
  have h := ((hf x hx).frequently_eq_iff_eventuallyEq (hg x hx)).mp he
  rw [eventuallyEq_iff_sub] at h ⊢
  exact meromorphicOrderAt_eq_top_iff.mp
    ((hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hx hy
      (meromorphicOrderAt_eq_top_iff.mpr h))

/-- In particular every residue is determined by the same local data. -/
theorem MeromorphicOn.residue_eq_of_frequently_eq
    {f g : ℂ → ℂ} {U : Set ℂ} {x y : ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (he : ∃ᶠ z in 𝓝[≠] x, f z = g z) : residue f y = residue g y :=
  residue_congr (hf.eventuallyEq_nhdsNE_of_frequently_eq hg hU hx hy he)

namespace Complex

variable {ι : Type*}

/-- Pointwise sum, with the usual convention for division by zero. -/
def partialFractionSum (p : ι → ℂ) (m : ι → ℝ) (z : ℂ) : ℂ :=
  ∑' i, (m i : ℂ) / (z - p i)

/-- The positive weights have a common positive lower bound. No injectivity,
enumeration of the poles, or uniform separation at infinity is required. -/
structure SummablePartialFractions (p : ι → ℂ) (m : ι → ℝ) : Prop where
  lower : ∃ c > 0, ∀ i, c ≤ m i
  converges : ∃ z, (∀ i, z ≠ p i) ∧ Summable fun i ↦ (m i : ℂ) / (z - p i)

namespace SummablePartialFractions

variable {p : ι → ℂ} {m : ι → ℝ} (h : SummablePartialFractions p m)
include h

theorem pos (i : ι) : 0 < m i := by
  obtain ⟨c, hc, hl⟩ := h.lower
  exact hc.trans_le (hl i)

private theorem anchor :
    ∃ t : ℂ, (∀ i, 0 < ‖t - p i‖) ∧ Summable fun i ↦ m i / ‖t - p i‖ := by
  obtain ⟨t, ht, hs⟩ := h.converges
  refine ⟨t, fun i ↦ norm_sub_pos_iff.mpr (ht i), hs.norm.congr fun i ↦ ?_⟩
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (h.pos i)]

theorem finite_near (z : ℂ) (R : ℝ) : {i | ‖z - p i‖ ≤ R}.Finite := by
  obtain ⟨c, hc, hl⟩ := h.lower
  obtain ⟨t, ht, hs⟩ := h.anchor
  have hf := (hs.tendsto_denominator_atTop hc hl ht).eventually
    (eventually_gt_atTop (‖t - z‖ + R))
  refine (eventually_cofinite.mp hf).subset fun i hi ↦ ?_
  exact not_lt.mpr ((norm_sub_le_norm_sub_add_norm_sub t z (p i)).trans
    (add_le_add le_rfl hi))

theorem finite_fiber (z : ℂ) : {i | p i = z}.Finite :=
  (h.finite_near z 0).subset fun i hi ↦ by simp [show p i = z from hi]

theorem exists_separation (z : ℂ) : ∃ r > 0, ∀ i, p i ≠ z → r ≤ ‖z - p i‖ := by
  have hc : (p '' {i | ‖z - p i‖ ≤ 1} \ {z}).Finite := ((h.finite_near z 1).image p).sdiff
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl z
    (show z ∈ (p '' {i | ‖z - p i‖ ≤ 1} \ {z})ᶜ by simp)
  refine ⟨min r 1, lt_min hr one_pos, fun i hi ↦ ?_⟩
  by_contra! hlt
  obtain ⟨hr', h₁⟩ := lt_min_iff.mp hlt
  apply (hb (a := p i) (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hr'))
  exact ⟨⟨i, h₁.le, rfl⟩, hi⟩

theorem summable (z : ℂ) : Summable fun i ↦ (m i : ℂ) / (z - p i) := by
  obtain ⟨c, hc, hl⟩ := h.lower
  obtain ⟨t, ht, hs⟩ := h.anchor
  apply Summable.of_norm
  simp only [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (h.pos _)]
  exact hs.div_of_le_add hc hl ht (C := ‖t - z‖)
    (fun i ↦ by rw [add_comm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _)

private theorem summable_fiber (z : ℂ) : Summable (fun i ↦ if p i = z then m i else 0) := by
  apply summable_of_hasFiniteSupport
  exact (h.finite_fiber z).subset fun i hi ↦ by
    by_contra hn
    exact hi (ite_eq_right hn)

/-- Residue at `z`, counted with all copies. -/
def weightAt (p : ι → ℂ) (m : ι → ℝ) (z : ℂ) : ℝ :=
  ∑' i, if p i = z then m i else 0

theorem weightAt_pos (i : ι) : 0 < weightAt p m (p i) := by
  refine (h.summable_fiber (p i)).tsum_pos (fun j ↦ ?_) i (by simpa using h.pos i)
  split
  · exact (h.pos _).le
  · exact le_rfl

theorem weightAt_eq_sum (z : ℂ) :
    weightAt p m z = ∑ i ∈ (h.finite_fiber z).toFinset, m i := by
  rw [weightAt, tsum_eq_sum (s := (h.finite_fiber z).toFinset)]
  · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left ((h.finite_fiber z).mem_toFinset.mp hi)
  · exact fun i hi ↦ ite_eq_right (fun he ↦ hi ((h.finite_fiber z).mem_toFinset.mpr he))

/-- Removing all terms at the center leaves an analytic function. -/
theorem analyticAt_sub (z : ℂ) : AnalyticAt ℂ
    (fun w ↦ partialFractionSum p m w - weightAt p m z / (w - z)) z := by
  let c (i : ι) : ℂ := if p i = z then 0 else m i
  have hf := Complex.hasSum_ofReal.mpr (h.summable_fiber z).hasSum
  have hs (w : ℂ) : HasSum (fun i ↦ c i / (w - p i) ^ 1)
      (partialFractionSum p m w - weightAt p m z / (w - z)) := by
    refine ((h.summable w).hasSum.sub (hf.div_const (w - z))).congr_fun fun i ↦ ?_
    by_cases hi : p i = z <;> simp [c, hi]
  obtain ⟨r, hr, hp⟩ := h.exists_separation z
  have ha := analyticAt_tsum_div_sub_pow (hs z).summable hr fun i hi ↦
    hp i (fun e ↦ hi (ite_eq_left e))
  exact ha.congr (Eventually.of_forall fun w ↦ (hs w).tsum_eq)

theorem meromorphic : Meromorphic (partialFractionSum p m) := by
  intro z
  have hs := h.analyticAt_sub z
  have hp : MeromorphicAt (fun w ↦ (weightAt p m z : ℂ) / (w - z)) z := by fun_prop
  simpa only [Pi.add_def, sub_add_cancel] using hs.meromorphicAt.add hp

/-- A local numerator after multiplication by the linear factor. -/
private theorem numerator (z : ℂ) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ f z = weightAt p m z ∧
      ∀ᶠ w in 𝓝[≠] z, (w - z) * partialFractionSum p m w = f w := by
  let a := (weightAt p m z : ℂ)
  refine ⟨fun w ↦ a + (w - z) * (partialFractionSum p m w - a / (w - z)),
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul (h.analyticAt_sub z)),
    by simp [a], ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw))]
  ring

theorem tendsto_sub_mul (z : ℂ) :
    Tendsto (fun w ↦ (w - z) * partialFractionSum p m w) (𝓝[≠] z) (𝓝 (weightAt p m z : ℂ)) := by
  obtain ⟨f, hf, he, ht⟩ := h.numerator z
  rw [← he]
  exact (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (ht.mono fun _ hw ↦ hw.symm)

theorem residue_eq (z : ℂ) : residue (partialFractionSum p m) z = weightAt p m z :=
  (h.meromorphic z).residue_eq_of_tendsto (h.tendsto_sub_mul z)

theorem order_eq_neg_one (i : ι) : meromorphicOrderAt (partialFractionSum p m) (p i) = -1 :=
  (h.meromorphic _).order_eq_neg_one_iff_tendsto_sub_mul.mpr
    ⟨_, ofReal_ne_zero.mpr (h.weightAt_pos i).ne', h.tendsto_sub_mul _⟩

theorem analyticAt_iff (z : ℂ) :
    AnalyticAt ℂ (partialFractionSum p m) z ↔ ∀ i, p i ≠ z := by
  refine ⟨fun ha i hi ↦ ?_, fun hz ↦ ?_⟩
  · subst z
    have hr := (h.meromorphic (p i)).residue_eq_zero ha.meromorphicOrderAt_nonneg
    rw [h.residue_eq] at hr
    exact ofReal_ne_zero.mpr (h.weightAt_pos i).ne' hr
  · simpa [weightAt, hz] using h.analyticAt_sub z

theorem analyticOnNhd_iff (U : Set ℂ) :
    AnalyticOnNhd ℂ (partialFractionSum p m) U ↔ ∀ i, p i ∉ U := by
  refine ⟨fun ha i hi ↦ (h.analyticAt_iff (p i)).mp (ha _ hi) i rfl, fun hp z hz ↦ ?_⟩
  exact (h.analyticAt_iff z).mpr fun i he ↦ hp i (he.symm ▸ hz)

/-- A single accumulation point detects all poles in a connected region. -/
theorem exists_analytic_iff {U : Set ℂ} {x : ℂ} (hU : IsPreconnected U) (hx : x ∈ U) :
    (∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧
      ∃ᶠ z in 𝓝[≠] x, F z = partialFractionSum p m z) ↔ ∀ i, p i ∉ U := by
  refine ⟨?_, fun hp ↦ ⟨_, (h.analyticOnNhd_iff U).mpr hp, (Eventually.of_forall fun _ ↦ rfl).frequently⟩⟩
  rintro ⟨F, ha, he⟩ i hi
  have hm : MeromorphicOn (partialFractionSum p m) U := fun z _ ↦ h.meromorphic z
  have hr := ha.meromorphicOn.residue_eq_of_frequently_eq hm hU hx hi he
  rw [h.residue_eq, (ha.meromorphicOn _ hi).residue_eq_zero
    (ha _ hi).meromorphicOrderAt_nonneg] at hr
  exact ofReal_ne_zero.mpr (h.weightAt_pos i).ne' hr.symm

end SummablePartialFractions
end Complex
