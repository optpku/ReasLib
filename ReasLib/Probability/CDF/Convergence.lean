/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Stieltjes.Quantile
public import ReasLib.Probability.CDF
public import ReasLib.Probability.CDF.Translation
public import ReasLib.Probability.ConvergenceInDistribution
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Tactic.TFAE
import ReasLib.MeasureTheory.Measure.Portmanteau
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Weak convergence of distribution functions

For defective distribution functions, weak convergence combines pointwise
convergence at continuity points of the limit with an upper bound on the
limsup of the total masses. Together these imply convergence of the masses.
The translation examples show how mass escaping to infinity can prevent weak
convergence.

For subprobability measures on the real line, weak convergence is equivalent
to weak convergence of the associated distribution functions. For probability
measures the mass condition is automatic. The module also relates convergence
in distribution of real random variables to bounded continuous test functions
and proves convergence of quantiles at interior continuity levels, hence
almost everywhere on the unit interval.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

/-- A sequence of defective distribution functions converges weakly to `F` when
`Fₙ x → F x` at every continuity point `x` of `F`, and the endpoint values satisfy the
sub-probability endpoint condition `F(∞) ≥ limsup Fₙ(∞)`. Using
`StieltjesFunction.sSup_range_eq_measure_univ_toReal`, this endpoint value is the total mass of the associated
Lebesgue--Stieltjes measure. For honest distribution functions, the endpoint condition is
automatic because every endpoint value is `1`. -/
@[expose] def distribution_function_weakly_converges_to
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ) : Prop :=
  IsDefectiveDistributionFunction F ∧
    (∀ n, IsDefectiveDistributionFunction (Fs n)) ∧
    (∀ ⦃x : ℝ⦄, ContinuousAt F x → Tendsto (fun n ↦ Fs n x) atTop (𝓝 (F x))) ∧
      (F.measure univ).toReal ≥ limsup (fun n ↦ ((Fs n).measure univ).toReal) atTop

namespace StieltjesFunction

/-- A sequence converges weakly to a limit exactly when both are defective distribution
functions, the evaluations converge at every continuity point of the limit, and the limsup of
the sequence's endpoint masses is at most the limit's endpoint mass. -/
theorem weaklyConvergesTo_iff
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ) :
    distribution_function_weakly_converges_to Fs F ↔
      IsDefectiveDistributionFunction F ∧
        (∀ n, IsDefectiveDistributionFunction (Fs n)) ∧
        (∀ ⦃x : ℝ⦄, ContinuousAt F x → Tendsto (fun n ↦ Fs n x) atTop (𝓝 (F x))) ∧
          (F.measure univ).toReal ≥ limsup (fun n ↦ ((Fs n).measure univ).toReal) atTop :=
  Iff.rfl

/-- Above every real threshold there is a continuity point of a
defective distribution function. -/
private theorem exists_continuityPoint_gt (F : StieltjesFunction ℝ)
    [IsDefectiveDistributionFunction F] (x : ℝ) :
    ∃ z > x, ContinuousAt F z := by
  let s : Set ℝ := {y | ¬ ContinuousAt F y}
  have hs_countable : s.Countable := F.mono.countable_not_continuousAt
  have hs_dense : Dense sᶜ := hs_countable.dense_compl ℝ
  -- Pick a point of the dense continuity set inside the open ray `(x, ∞)`.
  obtain ⟨z, hz_mem, hz_gt⟩ := hs_dense.exists_mem_open (U := Set.Ioi x) isOpen_Ioi
    ⟨x + 1, lt_add_of_pos_right x zero_lt_one⟩
  refine ⟨z, hz_gt, ?_⟩
  simpa [s] using hz_mem

/-- Continuity-point convergence bounds each value of the limit
distribution function by the liminf of the approximating endpoint masses. -/
private theorem apply_le_liminf_measure_univ_toReal
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (hF : IsDefectiveDistributionFunction F)
    (hFs : ∀ n, IsDefectiveDistributionFunction (Fs n))
    (hcont : ∀ ⦃x : ℝ⦄, ContinuousAt F x → Tendsto (fun n ↦ Fs n x) atTop (𝓝 (F x)))
    (x : ℝ) :
    F x ≤ liminf (fun n ↦ ((Fs n).measure univ).toReal) atTop := by
  obtain ⟨z, hz_gt, hz_cont⟩ := @exists_continuityPoint_gt F hF x
  have hxz : F x ≤ F z := F.mono hz_gt.le
  have hz_tendsto : Tendsto (fun n ↦ Fs n z) atTop (𝓝 (F z)) := hcont hz_cont
  have hz_liminf : liminf (fun n ↦ Fs n z) atTop = F z := by
    simpa using hz_tendsto.liminf_eq
  have h_eventually :
      ∀ᶠ n in atTop, Fs n z ≤ ((Fs n).measure univ).toReal :=
    Filter.Eventually.of_forall fun n ↦ @le_measure_univ_toReal (Fs n) (hFs n) z
  have h_endpoint_le_one : ∀ n, ((Fs n).measure univ).toReal ≤ 1 := by
    intro n
    rw [← @sSup_range_eq_measure_univ_toReal (Fs n) (hFs n)]
    exact csSup_le ⟨Fs n 0, mem_range_self 0⟩ fun y hy ↦ by
      rcases hy with ⟨w, rfl⟩
      exact (hFs n).le_one w
  have h_liminf_le :
      liminf (fun n ↦ Fs n z) atTop ≤
        liminf (fun n ↦ ((Fs n).measure univ).toReal) atTop := by
    -- Compare liminfs using the eventual pointwise domination by endpoint masses.
    refine Filter.liminf_le_liminf h_eventually ?_ ?_
    · exact Filter.isBoundedUnder_of_eventually_ge <|
        Filter.Eventually.of_forall fun n ↦ (hFs n).nonneg z
    · exact Filter.isCoboundedUnder_ge_of_le atTop h_endpoint_le_one
  -- First move from `x` to a larger continuity point `z`, then pass to the liminf.
  calc
    F x ≤ F z := hxz
    _ = liminf (fun n ↦ Fs n z) atTop := by symm; exact hz_liminf
    _ ≤ liminf (fun n ↦ ((Fs n).measure univ).toReal) atTop := h_liminf_le

-- Proof sketch: use monotonicity of defective distribution functions to compare `F(∞)` and
-- `Fₙ(∞)` with values at large continuity points of `F`; then pass to the limit in `n` and let
-- the continuity points tend to `+∞`.
/-- The continuity-point convergence part of weak convergence forces the endpoint value of the
limit distribution function to be bounded above by the limit inferior of the endpoint values of
the approximating sequence. -/
theorem measure_univ_toReal_le_liminf_of_tendsto_at_continuityPoints
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (hF : IsDefectiveDistributionFunction F)
    (hFs : ∀ n, IsDefectiveDistributionFunction (Fs n))
    (hcont : ∀ ⦃x : ℝ⦄, ContinuousAt F x → Tendsto (fun n ↦ Fs n x) atTop (𝓝 (F x))) :
    (F.measure Set.univ).toReal ≤ liminf (fun n ↦ ((Fs n).measure Set.univ).toReal) atTop := by
  -- Rewrite the endpoint value as the supremum of the range and bound every range point.
  rw [← @sSup_range_eq_measure_univ_toReal F hF]
  refine csSup_le ?_ ?_
  · exact ⟨F 0, mem_range_self 0⟩
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact apply_le_liminf_measure_univ_toReal Fs F hF hFs hcont x

/-- Every real Stieltjes function has a continuity point below any real threshold. -/
private theorem exists_continuityPoint_lt (G : StieltjesFunction ℝ) (x : ℝ) :
    ∃ z < x, ContinuousAt G z := by
  let s : Set ℝ := {y | ¬ ContinuousAt G y}
  have hs_countable : s.Countable := G.mono.countable_not_continuousAt
  have hs_dense : Dense sᶜ := hs_countable.dense_compl ℝ
  -- Pick a point of the dense continuity set inside the open ray `(-∞, x)`.
  obtain ⟨z, hz_mem, hz_lt⟩ := hs_dense.exists_mem_open (U := Set.Iio x) isOpen_Iio
    ⟨x - 1, sub_lt_self x zero_lt_one⟩
  refine ⟨z, hz_lt, ?_⟩
  simpa [s] using hz_mem

/-- The translates `x ↦ F (x + n)` cannot converge to a defective distribution function
at all of its continuity points. -/
private theorem rightShiftedLimitAtSmallContinuityPointContradiction
    (F G : StieltjesFunction ℝ) [IsDistributionFunction F]
    (hG : IsDefectiveDistributionFunction G)
    (hcont : ∀ ⦃x : ℝ⦄, ContinuousAt G x →
      Tendsto (fun n : ℕ ↦ F.translate (n : ℝ) x) atTop (𝓝 (G x))) :
    False := by
  have hsmall : ∀ᶠ y in atBot, G y < (1 / 2 : ℝ) :=
    hG.tendsto_atBot_zero.eventually_lt_const (by norm_num)
  obtain ⟨x, hx⟩ := hsmall.exists
  obtain ⟨z, hz_lt, hz_cont⟩ := exists_continuityPoint_lt G x
  have hz_small : G z < (1 / 2 : ℝ) := lt_of_le_of_lt (G.mono hz_lt.le) hx
  -- Uniqueness forces the limit value to be the pointwise translation limit.
  have hz_eq : G z = 1 :=
    tendsto_nhds_unique (hcont hz_cont) (F.tendsto_translate_natCast_one z)
  rw [hz_eq] at hz_small
  norm_num at hz_small

/-- The translates `x ↦ F (x + n)` of a distribution function have no weak limit among
defective distribution functions. Their pointwise limit is `1`, which cannot agree
with a defective limit at every continuity point. -/
theorem not_weaklyConvergesTo_translate_natCast
    (F : StieltjesFunction ℝ) [IsDistributionFunction F] {G : StieltjesFunction ℝ} :
    ¬ distribution_function_weakly_converges_to (fun n : ℕ ↦ F.translate (n : ℝ)) G := by
  intro hweak
  obtain ⟨hG, _, hcont, _⟩ := (weaklyConvergesTo_iff _ _).mp hweak
  exact rightShiftedLimitAtSmallContinuityPointContradiction F G hG hcont

/-- Each translate `x ↦ F (x - n)` of a distribution function has total mass `1`. -/
private theorem leftShiftedEndpointMass_eq_one
    (F : StieltjesFunction ℝ) [IsDistributionFunction F] (n : ℕ) :
    ((F.translate (-(n : ℝ))).measure Set.univ).toReal = 1 := by
  have hFn : IsDistributionFunction (F.translate (-(n : ℝ))) := inferInstance
  rw [StieltjesFunction.measure_univ (F.translate (-(n : ℝ)))
    hFn.toIsDefectiveDistributionFunction.tendsto_atBot_zero hFn.tendsto_atTop_one]
  simp

/-- The zero Stieltjes function has total mass `0`. -/
private theorem zeroEndpointMass_eq_zero :
    ((0 : StieltjesFunction ℝ).measure Set.univ).toReal = 0 := by
  simp [StieltjesFunction.measure_zero]

/-- The limsup of the total masses of the translates `x ↦ F (x - n)` of a distribution
function is `1`. -/
private theorem leftShiftedEndpointMass_limsup_eq_one
    (F : StieltjesFunction ℝ) [IsDistributionFunction F] :
    limsup (fun n : ℕ ↦ ((F.translate (-(n : ℝ))).measure Set.univ).toReal) atTop = 1 := by
  have hmass_fun :
      (fun n : ℕ ↦ ((F.translate (-(n : ℝ))).measure Set.univ).toReal) =
        fun _ : ℕ ↦ (1 : ℝ) := funext (leftShiftedEndpointMass_eq_one F)
  rw [hmass_fun, limsup_const]

/-- The translates `x ↦ F (x - n)` of a distribution function converge pointwise to zero
but fail to converge weakly to zero. Each translate has total mass `1`, so the limsup
of those masses exceeds the zero function's total mass. -/
theorem not_weaklyConvergesTo_zero_translate_neg_natCast
    (F : StieltjesFunction ℝ) [IsDistributionFunction F] :
    ¬ distribution_function_weakly_converges_to (fun n : ℕ ↦ F.translate (-(n : ℝ))) 0 := by
  intro hweak
  obtain ⟨_, _, _, hmass⟩ := (weaklyConvergesTo_iff _ _).mp hweak
  rw [zeroEndpointMass_eq_zero, leftShiftedEndpointMass_limsup_eq_one F] at hmass
  norm_num at hmass

section Quantile

variable {Fs : ℕ → StieltjesFunction ℝ} {F : StieltjesFunction ℝ}

/-- If probability distribution functions converge weakly to `F`, their left-continuous
inverses converge at every interior level where the quantile of `F` is continuous. -/
theorem tendsto_quantile_of_weaklyConvergesTo
    (hF : IsDistributionFunction F) (hFs : ∀ n, IsDistributionFunction (Fs n)) :
    distribution_function_weakly_converges_to Fs F →
    ∀ {u : ℝ}, (hu : u ∈ Ioo (0 : ℝ) 1) →
      (hcont : ContinuousWithinAt F.quantile (Ioo (0 : ℝ) 1) u) →
      Tendsto (fun n ↦ (Fs n).quantile u) atTop (𝓝 (F.quantile u)) := by
  intro hconv u hu hcont
  obtain ⟨_, _, hpointwise, _⟩ := (weaklyConvergesTo_iff Fs F).mp hconv
  have hbot := hF.toIsDefectiveDistributionFunction.tendsto_atBot_zero
  have hcontAt : ContinuousAt F.quantile u :=
    (continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds hu)).mp hcont
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt F x}
  have hDcount : D.Countable := F.mono.countable_not_continuousAt
  have hDdense : Dense Dᶜ := hDcount.dense_compl ℝ
  -- Trap the approximating quantiles between continuity points of the limit CDF.
  rw [tendsto_order]
  constructor
  · intro a ha
    have hcontLeft : ContinuousWithinAt F.quantile (Iio u) u :=
      hcontAt.continuousWithinAt
    have hleftValue : {t : ℝ | a < F.quantile t} ∈ 𝓝[<] u :=
      hcontLeft (Ioi_mem_nhds ha)
    have hleftDomain : Ioo (0 : ℝ) u ∈ 𝓝[<] u := Ioo_mem_nhdsLT hu.1
    have hleftEventually : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (0 : ℝ) u ∧ a < F.quantile t := by
      filter_upwards [hleftDomain, hleftValue] with t ht hval
      exact ⟨ht, hval⟩
    obtain ⟨u₁, hu₁, hau₁⟩ := hleftEventually.exists
    obtain ⟨x, hxD, hx⟩ := hDdense.exists_between hau₁
    have hxcont : ContinuousAt F x := by
      simpa [D] using hxD
    have hFx_lt_u₁ : F x < u₁ :=
      lt_of_not_ge fun h ↦ not_le_of_gt hx.2 (F.quantile_le_of_le hbot hu₁.1 h)
    have hxEventually : ∀ᶠ n in atTop, Fs n x < u :=
      (hpointwise hxcont).eventually_lt_const (hFx_lt_u₁.trans hu₁.2)
    filter_upwards [hxEventually] with n hn
    exact hx.1.trans ((Fs n).lt_quantile_of_lt
      (hFs n).toIsDefectiveDistributionFunction.tendsto_atBot_zero
      (hFs n).tendsto_atTop_one hu.1 hu.2 hn)
  · intro b hb
    have hcontRight : ContinuousWithinAt F.quantile (Ioi u) u :=
      hcontAt.continuousWithinAt
    have hrightValue : {t : ℝ | F.quantile t < b} ∈ 𝓝[>] u :=
      hcontRight (Iio_mem_nhds hb)
    have hrightDomain : Ioo u (1 : ℝ) ∈ 𝓝[>] u := Ioo_mem_nhdsGT hu.2
    have hrightEventually : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u (1 : ℝ) ∧ F.quantile t < b := by
      filter_upwards [hrightDomain, hrightValue] with t ht hval
      exact ⟨ht, hval⟩
    obtain ⟨u₂, hu₂, hu₂b⟩ := hrightEventually.exists
    obtain ⟨y, hyD, hy⟩ := hDdense.exists_between hu₂b
    have hycont : ContinuousAt F y := by
      simpa [D] using hyD
    have hu₂_le_Fy : u₂ ≤ F y :=
      (F.quantile_le_iff hbot hF.tendsto_atTop_one (hu.1.trans hu₂.1) hu₂.2).mp hy.1.le
    have hyEventually : ∀ᶠ n in atTop, u ≤ Fs n y :=
      (hpointwise hycont).eventually_const_le (hu₂.1.trans_le hu₂_le_Fy)
    filter_upwards [hyEventually] with n hn
    exact lt_of_le_of_lt ((Fs n).quantile_le_of_le
      (hFs n).toIsDefectiveDistributionFunction.tendsto_atBot_zero hu.1 hn) hy.2

/-- Under weak convergence of probability distribution functions, the quantiles converge
for Lebesgue-almost every level in the open unit interval. -/
theorem ae_tendsto_quantile_of_weaklyConvergesTo
    (hF : IsDistributionFunction F) (hFs : ∀ n, IsDistributionFunction (Fs n)) :
    distribution_function_weakly_converges_to Fs F →
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n ↦ (Fs n).quantile u) atTop (𝓝 (F.quantile u)) := by
  intro hconv
  have hcont := F.ae_continuousWithinAt_quantile
    hF.toIsDefectiveDistributionFunction.tendsto_atBot_zero hF.tendsto_atTop_one volume
  -- The limit quantile's discontinuities form a Lebesgue-null exceptional set.
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hcont] with u hucont hu
  exact tendsto_quantile_of_weaklyConvergesTo hF hFs hconv hu (hucont hu)

end Quantile

end StieltjesFunction

-- Proof sketch: combine the endpoint limsup inequality from
-- `StieltjesFunction.weaklyConvergesTo_iff` with
-- `StieltjesFunction.measure_univ_toReal_le_liminf_of_tendsto_at_continuityPoints`; then `liminf` and
-- `limsup` squeeze the endpoint values to the same limit.
/-- Under weak convergence of defective distribution functions, the endpoint values `Fₙ(∞)`
converge to `F(∞)`. -/
theorem tendsto_distribution_function_at_top_value_of_weak_convergence
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (h : distribution_function_weakly_converges_to Fs F) :
    Tendsto (fun n ↦ ((Fs n).measure univ).toReal) atTop
      (𝓝 ((F.measure univ).toReal)) := by
  rcases h with ⟨hF, hFs, hcont, hlimsup⟩
  have h_liminf :
      (F.measure univ).toReal ≤ liminf (fun n ↦ ((Fs n).measure univ).toReal) atTop :=
    StieltjesFunction.measure_univ_toReal_le_liminf_of_tendsto_at_continuityPoints Fs F hF hFs hcont
  have h_bddAbove :
      Filter.IsBoundedUnder (fun x y : ℝ ↦ x ≤ y) atTop
        (fun n ↦ ((Fs n).measure univ).toReal) := by
    -- The endpoint masses are uniformly bounded above by `1`.
    refine Filter.isBoundedUnder_of_eventually_le (a := 1) <|
      Filter.Eventually.of_forall fun n ↦ ?_
    rw [← @StieltjesFunction.sSup_range_eq_measure_univ_toReal (Fs n) (hFs n)]
    exact csSup_le ⟨Fs n 0, mem_range_self 0⟩ fun y hy ↦ by
      rcases hy with ⟨z, rfl⟩
      exact (hFs n).le_one z
  have h_bddBelow :
      Filter.IsBoundedUnder (fun x y : ℝ ↦ x ≥ y) atTop
        (fun n ↦ ((Fs n).measure univ).toReal) := by
    -- Nonnegativity of `ENNReal.toReal` gives a global lower bound by `0`.
    refine Filter.isBoundedUnder_of_eventually_ge (a := 0) <|
      Filter.Eventually.of_forall fun n ↦ ?_
    exact ENNReal.toReal_nonneg
  -- The liminf lower bound and the defining limsup upper bound force convergence.
  exact tendsto_of_le_liminf_of_limsup_le h_liminf hlimsup h_bddAbove h_bddBelow

namespace MeasureTheory.FiniteMeasure

open ProbabilityTheory

private theorem isSubProbabilityMeasure_of_mass_le_one (μ : FiniteMeasure ℝ)
    (hμ : μ.mass ≤ 1) : IsSubProbabilityMeasure (μ : Measure ℝ) := by
  refine ⟨?_⟩
  have hmass : (μ.mass : ENNReal) ≤ 1 := by
    exact_mod_cast hμ
  simpa [FiniteMeasure.ennreal_mass] using hmass

private theorem finiteCdf_defective_of_mass_le_one
    (μ : FiniteMeasure ℝ) (hμ : μ.mass ≤ 1) :
    IsDefectiveDistributionFunction (finiteCdf μ) :=
  @instIsDefectiveDistributionFunction_finiteCdf μ
    (isSubProbabilityMeasure_of_mass_le_one μ hμ)

/-- The endpoint value of the finite CDF is the total mass of the measure. -/
private theorem finiteCdf_measure_univ_toReal_eq_mass
    (μ : FiniteMeasure ℝ) :
    ((finiteCdf μ).measure Set.univ).toReal = μ.mass := by
  rw [finiteCdf_measure (μ : Measure ℝ)]
  change ENNReal.toReal ((μ : Measure ℝ) Set.univ) = μ Set.univ
  exact ENNReal.coe_toReal (μ Set.univ)

/-- For sub-probability finite measures on `ℝ`, weak convergence of the associated defective
distribution functions is exactly convergence of the total masses together with pointwise
convergence at every continuity point of the limiting distribution function. -/
theorem finiteCdf_weaklyConvergesTo_iff
    (μs : ℕ → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (hμ : μ.mass ≤ 1) (hμs : ∀ n, (μs n).mass ≤ 1) :
    distribution_function_weakly_converges_to
      (fun n ↦ finiteCdf (μs n))
      (finiteCdf μ) ↔
      Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 μ.mass) ∧
        ∀ ⦃x : ℝ⦄, ContinuousAt (finiteCdf μ) x →
          Tendsto (fun n ↦ finiteCdf (μs n) x) atTop
            (𝓝 (finiteCdf μ x)) := by
  have hSeq :
      (fun n ↦ ((finiteCdf (μs n)).measure Set.univ).toReal) =
        fun n ↦ ((μs n).mass : ℝ) := by
    funext n
    exact finiteCdf_measure_univ_toReal_eq_mass (μs n)
  have hLim : ((finiteCdf μ).measure Set.univ).toReal = (μ.mass : ℝ) :=
    finiteCdf_measure_univ_toReal_eq_mass μ
  constructor
  · intro hdf
    have htop :=
      tendsto_distribution_function_at_top_value_of_weak_convergence
        (fun n ↦ finiteCdf (μs n))
        (finiteCdf μ) hdf
    refine ⟨?_, hdf.2.2.1⟩
    -- Endpoint convergence gives convergence of the total masses by Stieltjes recovery.
    have hmassReal : Tendsto (fun n ↦ ((μs n).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) := by
      rw [← hLim]
      simpa [hSeq] using htop
    exact (NNReal.tendsto_coe).1 hmassReal
  · intro h
    rcases h with ⟨hmass, hcont⟩
    have hmassReal : Tendsto (fun n ↦ ((μs n).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) :=
      (NNReal.tendsto_coe).2 hmass
    have hmassTop :
        Tendsto (fun n ↦ ((finiteCdf (μs n)).measure Set.univ).toReal)
          atTop (𝓝 (((finiteCdf μ).measure Set.univ).toReal)) := by
      -- Proof comment: convert total-mass convergence into endpoint-value convergence.
      rw [hLim]
      simpa [hSeq] using hmassReal
    refine ⟨?_, ?_, hcont, ?_⟩
    · exact finiteCdf_defective_of_mass_le_one μ hμ
    · intro n
      exact
        finiteCdf_defective_of_mass_le_one
          (μs n) (hμs n)
    simp [hmassTop.limsup_eq]

/-- If `finiteCdf μ` is continuous at `x`, then the
ray `Set.Iic x` is a `μ`-continuity set. -/
private theorem measureFrontier_Iic_eq_zero_of_continuousAt_finiteCdf
    (μ : FiniteMeasure ℝ) {x : ℝ}
    (hx : ContinuousAt (finiteCdf μ) x) :
    μ (frontier (Set.Iic x)) = 0 := by
  rw [frontier_Iic]
  rw [FiniteMeasure.null_iff_toMeasure_null]
  rw [← finiteCdf_measure (μ : Measure ℝ)]
  rw [StieltjesFunction.measure_singleton]
  have hmono := (finiteCdf μ).mono
  -- Proof comment: continuity identifies the left limit with the right-continuous Stieltjes
  -- value, so the singleton jump vanishes.
  have hleftRight :
      Function.leftLim (finiteCdf μ) x =
        Function.rightLim (finiteCdf μ) x :=
    (hmono.continuousAt_iff_leftLim_eq_rightLim).1 hx
  have hleft :
      Function.leftLim (finiteCdf μ) x =
        finiteCdf μ x := by
    simpa [StieltjesFunction.rightLim_eq] using hleftRight
  rw [hleft]
  simp

/-- Under weak convergence of finite CDFs, the masses of an `Ioc` interval converge
when both endpoints are continuity points of the limiting CDF. -/
private theorem tendsto_apply_Ioc_of_finiteCdf_weaklyConvergesTo
    (μs : ℕ → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (hdf :
      distribution_function_weakly_converges_to
        (fun n ↦ finiteCdf (μs n))
        (finiteCdf μ))
    {a b : ℝ}
    (ha : ContinuousAt (finiteCdf μ) a)
    (hb : ContinuousAt (finiteCdf μ) b) :
    Tendsto (fun n ↦ μs n (Set.Ioc a b)) atTop (𝓝 (μ (Set.Ioc a b))) := by
  rcases hdf with ⟨_, _, hpointwise, _⟩
  have ha_tendsto :
      Tendsto (fun n ↦ finiteCdf (μs n) a) atTop
        (𝓝 (finiteCdf μ a)) :=
    hpointwise ha
  have hb_tendsto :
      Tendsto (fun n ↦ finiteCdf (μs n) b) atTop
        (𝓝 (finiteCdf μ b)) :=
    hpointwise hb
  -- Proof comment: rewrite the interval masses as Stieltjes increments, so the convergence
  -- follows from subtraction of the endpoint limits.
  have hdiff :
      Tendsto
        (fun n ↦ finiteCdf (μs n) b - finiteCdf (μs n) a)
        atTop
        (𝓝 (finiteCdf μ b - finiteCdf μ a)) :=
    hb_tendsto.sub ha_tendsto
  let νs : ℕ → ENNReal := fun n ↦ (finiteCdf (μs n)).measure (Set.Ioc a b)
  have hEqF :
      (finiteCdf μ).measure (Set.Ioc a b) =
        ENNReal.ofReal (finiteCdf μ b - finiteCdf μ a) := by
    rw [StieltjesFunction.measure_Ioc]
  have hEq :
      ∀ n,
        νs n =
          ENNReal.ofReal
            (finiteCdf (μs n) b - finiteCdf (μs n) a) := by
    intro n
    dsimp [νs]
    rw [StieltjesFunction.measure_Ioc]
  have hIoc :
      Tendsto
        (fun n ↦
          ENNReal.ofReal
            (finiteCdf (μs n) b - finiteCdf (μs n) a))
        atTop
        (𝓝
          (ENNReal.ofReal
            (finiteCdf μ b - finiteCdf μ a))) := by
    simpa using ENNReal.tendsto_ofReal hdiff
  have hνs :
      Tendsto νs atTop (𝓝 ((finiteCdf μ).measure (Set.Ioc a b))) := by
    exact Tendsto.congr' (Filter.Eventually.of_forall fun n ↦ (hEq n).symm) <| by
      simpa [hEqF] using hIoc
  have hνsNNReal :
      Tendsto (fun n ↦ (νs n).toNNReal) atTop
        (𝓝 (((finiteCdf μ).measure (Set.Ioc a b)).toNNReal)) := by
    have hfinite :
        (finiteCdf μ).measure (Set.Ioc a b) ≠ ⊤ := by
      rw [finiteCdf_measure (μ : Measure ℝ)]
      exact measure_ne_top (μ := (μ : Measure ℝ)) (Set.Ioc a b)
    exact (ENNReal.tendsto_toNNReal hfinite).comp hνs
  have hSeq :
      (fun n ↦ (νs n).toNNReal) = fun n ↦ μs n (Set.Ioc a b) := by
    funext n
    dsimp [νs]
    rw [finiteCdf_measure (μs n : Measure ℝ)]
    rfl
  have hLim :
      ((finiteCdf μ).measure (Set.Ioc a b)).toNNReal = μ (Set.Ioc a b) := by
    rw [finiteCdf_measure (μ : Measure ℝ)]
    rfl
  rw [← hLim]
  simpa [hSeq] using hνsNNReal

/-- Every open neighborhood of a point contains an `Ioc` neighborhood of that point
whose endpoints are continuity points of `finiteCdf μ`. -/
private theorem existsContinuityIocMemNhdsSubset
    (μ : FiniteMeasure ℝ) {G : Set ℝ}
    (hG : IsOpen G) {x : ℝ} (hx : x ∈ G) :
    ∃ a b : ℝ,
      ContinuousAt (finiteCdf μ) a ∧
        ContinuousAt (finiteCdf μ) b ∧
        a < b ∧ Set.Ioc a b ∈ 𝓝 x ∧ Set.Ioc a b ⊆ G := by
  let F := finiteCdf μ
  let C : Set ℝ := {y | ContinuousAt F y}
  have hC_dense : Dense C := by
    let D : Set ℝ := {y | ¬ ContinuousAt F y}
    have hD_countable : D.Countable := F.mono.countable_not_continuousAt
    have hD_dense : Dense Dᶜ := hD_countable.dense_compl ℝ
    simpa [C, D, compl_ofPred] using hD_dense
  -- Proof comment: shrink the neighborhood to an open interval around `x`, then pick
  -- continuity points on both sides using density of the continuity set.
  rcases mem_nhds_iff_exists_Ioo_subset.1 (hG.mem_nhds hx) with ⟨l, r, hxIoo, hsubset⟩
  obtain ⟨a, haC, ha_between⟩ := hC_dense.exists_between hxIoo.1
  obtain ⟨b, hbC, hb_between⟩ := hC_dense.exists_between hxIoo.2
  refine ⟨a, b, ?_, ?_, ha_between.2.trans hb_between.1,
    Ioc_mem_nhds ha_between.2 hb_between.1, ?_⟩
  · simpa [C, F] using haC
  · simpa [C, F] using hbC
  · intro y hy
    have hy_left : l < y := lt_trans ha_between.1 hy.1
    have hy_right : y < r := lt_of_le_of_lt hy.2 hb_between.2
    exact hsubset ⟨hy_left, hy_right⟩

/-- For finite measures of mass at most one with a nonzero limit measure, weak
convergence of the finite CDFs implies weak convergence of the normalized probability measures. -/
private theorem tendstoNormalize_of_finiteCdf_weaklyConvergesTo
    (μs : ℕ → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (hμ : μ.mass ≤ 1) (hμs : ∀ n, (μs n).mass ≤ 1)
    (hdf :
      distribution_function_weakly_converges_to
        (fun n ↦ finiteCdf (μs n))
        (finiteCdf μ))
    (hμ_ne : μ ≠ 0) :
    Tendsto (fun n ↦ (μs n).normalize) atTop (𝓝 μ.normalize) := by
  let C : Set ℝ := {x | ContinuousAt (finiteCdf μ) x}
  let S : Set (Set ℝ) := {s | ∃ a ∈ C, ∃ b ∈ C, a < b ∧ Set.Ioc a b = s}
  have hmass :=
    ((finiteCdf_weaklyConvergesTo_iff μs μ hμ hμs).mp hdf).1
  have hne :
      ∀ᶠ n in atTop, μs n ≠ 0 :=
    MeasureTheory.FiniteMeasure.eventually_ne_zero_of_tendsto_mass_nonzero
      (μs := μs) (μ := μ) hmass hμ_ne
  have hmassInv :
      Tendsto (fun n ↦ ((μs n).mass)⁻¹) atTop (𝓝 (μ.mass⁻¹)) :=
    Tendsto.inv₀ hmass (μ.mass_nonzero_iff.mpr hμ_ne)
  have hS : IsPiSystem S := by
    simpa [S] using isPiSystem_Ioc_mem C C
  -- Proof comment: the continuity-endpoint `Ioc` intervals form a generating π-system, and both
  -- the normalized sequence and the limit agree there by the interval-mass convergence helper.
  refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · intro s hs
    rcases hs with ⟨a, _, b, _, _, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a, b, ha, hb, hab, hnhds, hsub⟩ :=
      existsContinuityIocMemNhdsSubset μ hu hx
    refine ⟨Set.Ioc a b, ?_, hnhds, hsub⟩
    exact ⟨a, by simpa [C] using ha, b, by simpa [C] using hb, hab, rfl⟩
  · intro s hs
    rcases hs with ⟨a, haC, b, hbC, _hab, rfl⟩
    have hIoc :
        Tendsto (fun n ↦ μs n (Set.Ioc a b)) atTop (𝓝 (μ (Set.Ioc a b))) :=
      tendsto_apply_Ioc_of_finiteCdf_weaklyConvergesTo μs μ hdf
        (by simpa [C] using haC) (by simpa [C] using hbC)
    have hMul :
        Tendsto (fun n ↦ ((μs n).mass)⁻¹ * μs n (Set.Ioc a b)) atTop
          (𝓝 (μ.mass⁻¹ * μ (Set.Ioc a b))) :=
      hmassInv.mul hIoc
    have hEventually :
        ∀ᶠ n in atTop,
          (μs n).normalize (Set.Ioc a b) = ((μs n).mass)⁻¹ * μs n (Set.Ioc a b) := by
      filter_upwards [hne] with n hn
      exact (μs n).normalize_eq_of_nonzero hn (Set.Ioc a b)
    -- Proof comment: after eventual nonzeroness, normalization is just multiplication by the
    -- inverse mass on each fixed interval.
    refine (tendsto_congr' hEventually).2 ?_
    rw [μ.normalize_eq_of_nonzero hμ_ne (Set.Ioc a b)]
    exact hMul

/-- For finite measures on `ℝ` of mass at most one, weak convergence is equivalent to weak
convergence of the corresponding defective distribution functions. By
`finiteCdf_weaklyConvergesTo_iff`, this amounts to convergence of the total masses and
pointwise convergence at every continuity point of the limiting distribution function. -/
theorem tendsto_iff_finiteCdf_weaklyConvergesTo
    (μs : ℕ → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (hμ : μ.mass ≤ 1) (hμs : ∀ n, (μs n).mass ≤ 1) :
    Tendsto μs atTop (𝓝 μ) ↔
      distribution_function_weakly_converges_to
        (fun n ↦ finiteCdf (μs n))
        (finiteCdf μ) := by
  constructor
  · intro hweak
    have hnullBoundary :
        ∀ A : Set ℝ, MeasurableSet A → μ (frontier A) = 0 →
          Tendsto (fun n ↦ μs n A) atTop (𝓝 (μ A)) :=
      ((FiniteMeasure.portmanteau_subprobability_tfae μs μ hμ hμs).1.out 1 6).mp hweak
    have hmass : Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 μ.mass) := by
      -- Proof comment: the continuity-set clause applied to `Set.univ` gives convergence of the
      -- total masses.
      change Tendsto (fun n ↦ μs n Set.univ) atTop (𝓝 (μ Set.univ))
      exact hnullBoundary Set.univ MeasurableSet.univ (by simp [frontier_univ])
    have hpoint :
        ∀ ⦃x : ℝ⦄, ContinuousAt (finiteCdf μ) x →
          Tendsto (fun n ↦ finiteCdf (μs n) x) atTop
            (𝓝 (finiteCdf μ x)) := by
      intro x hx
      have hIic : Tendsto (fun n ↦ μs n (Set.Iic x)) atTop (𝓝 (μ (Set.Iic x))) :=
        hnullBoundary (Set.Iic x) measurableSet_Iic
          (measureFrontier_Iic_eq_zero_of_continuousAt_finiteCdf μ hx)
      -- Proof comment: rewrite the ray masses as distribution-function values.
      have hIicReal :
          Tendsto (fun n ↦ ((μs n (Set.Iic x) : NNReal) : ℝ)) atTop
            (𝓝 ((μ (Set.Iic x) : NNReal) : ℝ)) :=
        (NNReal.tendsto_coe).2 hIic
      simpa only [finiteCdf_apply, measureReal_eq_coe_coeFn] using hIicReal
    exact (finiteCdf_weaklyConvergesTo_iff μs μ hμ hμs).mpr ⟨hmass, hpoint⟩
  · intro hdf
    have hmass :=
      ((finiteCdf_weaklyConvergesTo_iff μs μ hμ hμs).mp hdf).1
    by_cases hμ_zero : μ = 0
    · -- Proof comment: if the limit mass is zero, mass convergence already forces weak
      -- convergence to the zero finite measure.
      simpa [hμ_zero] using
        (FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa [hμ_zero] using hmass))
    · have hnorm :=
        tendstoNormalize_of_finiteCdf_weaklyConvergesTo μs μ hμ hμs hdf hμ_zero
      exact (FiniteMeasure.tendsto_normalize_iff_tendsto hμ_zero).mp ⟨hnorm, hmass⟩

end MeasureTheory.FiniteMeasure

namespace MeasureTheory

open ProbabilityTheory

/-- A sequence of real probability measures converges weakly to `ν` if and only if its cumulative
distribution functions converge pointwise at every continuity point of the CDF of `ν`. -/
theorem ProbabilityMeasure.tendsto_iff_cdf_tendsto
    {νs : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} :
    Tendsto νs atTop (𝓝 ν) ↔
      ∀ x : ℝ, ContinuousAt (cdf (ν : Measure ℝ)) x →
        Tendsto (fun n ↦ cdf (νs n : Measure ℝ) x) atTop (𝓝 (cdf (ν : Measure ℝ) x)) := by
  have hν : ν.toFiniteMeasure.mass ≤ 1 := ν.mass_toFiniteMeasure.le
  have hνs (n : ℕ) : (νs n).toFiniteMeasure.mass ≤ 1 := (νs n).mass_toFiniteMeasure.le
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  change Tendsto (fun n ↦ (νs n).toFiniteMeasure) atTop (𝓝 ν.toFiniteMeasure) ↔ _
  rw [FiniteMeasure.tendsto_iff_finiteCdf_weaklyConvergesTo _ _ hν hνs,
    FiniteMeasure.finiteCdf_weaklyConvergesTo_iff _ _ hν hνs]
  -- The mass condition is automatic, since all the laws have mass one.
  simp only [ProbabilityMeasure.mass_toFiniteMeasure, tendsto_const_nhds, true_and,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, cdf_eq_finiteCdf]

universe u v

variable {Ω : ℕ → Type u} {Ω' : Type v}
variable {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
variable {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
variable {μ' : Measure Ω'} [IsProbabilityMeasure μ']
variable {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}

/-- For almost everywhere measurable real random variables `X n` and `Z` on their respective
probability spaces, convergence in distribution to `Z`, convergence of expectations against every
bounded continuous real test function, and convergence of the cumulative distribution functions at
every continuity point of the CDF of the law of `Z` are equivalent. -/
theorem tendstoInDistribution_real_tfae
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hZ : AEMeasurable Z μ') :
    List.TFAE
      [ TendstoInDistribution X atTop Z μ μ'
      , ∀ f : (ℝ →ᵇ ℝ),
          Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂μ n) atTop (𝓝 (∫ ω, f (Z ω) ∂μ'))
      , ∀ x : ℝ,
          ContinuousAt (cdf (μ'.map Z)) x →
            Tendsto (fun n ↦ cdf ((μ n).map (X n)) x) atTop (𝓝 (cdf (μ'.map Z) x))
      ] := by
  let ν : ProbabilityMeasure ℝ := ⟨μ'.map Z, Measure.isProbabilityMeasure_map hZ⟩
  let νs : ℕ → ProbabilityMeasure ℝ :=
    fun n ↦ ⟨(μ n).map (X n), Measure.isProbabilityMeasure_map (hX n)⟩
  have hZlaw : HasLaw Z (ν : Measure ℝ) μ' := ⟨hZ, rfl⟩
  have hXlaw : ∀ n, HasLaw (X n) ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) (μ n) :=
    fun n ↦ ⟨hX n, rfl⟩
  -- Weak convergence tests the laws by integration, and HasLaw transports these
  -- integrals to expectations on the original probability spaces.
  tfae_have 1 ↔ 2 := by
    constructor
    · intro h
      have hν : Tendsto νs atTop (𝓝 ν) :=
        (tendstoInDistribution_iff_tendsto_limit_law hX hZlaw).1 h
      intro f
      have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) f
      have hmap :
          (fun n ↦ ∫ x, f x ∂((νs n : ProbabilityMeasure ℝ) : Measure ℝ)) =
            fun n ↦ ∫ ω, f (X n ω) ∂μ n := by
        funext n
        symm
        simpa [νs, Function.comp] using
          (hXlaw n).integral_comp f.continuous.aestronglyMeasurable
      have hlim :
          ∫ x, f x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
            ∫ ω, f (Z ω) ∂μ' := by
        simpa [ν, Function.comp] using
          (hZlaw.integral_comp f.continuous.aestronglyMeasurable).symm
      simpa [hmap, hlim] using hf
    · intro h
      have hν : Tendsto νs atTop (𝓝 ν) := by
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro f
        have hf := h f
        have hmap :
            (fun n ↦ ∫ x, f x ∂((νs n : ProbabilityMeasure ℝ) : Measure ℝ)) =
              fun n ↦ ∫ ω, f (X n ω) ∂μ n := by
          funext n
          symm
          simpa [νs, Function.comp] using
            (hXlaw n).integral_comp f.continuous.aestronglyMeasurable
        have hlim :
            ∫ x, f x ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
              ∫ ω, f (Z ω) ∂μ' := by
          simpa [ν, Function.comp] using
            (hZlaw.integral_comp f.continuous.aestronglyMeasurable).symm
        simpa [hmap, hlim] using hf
      exact
        (tendstoInDistribution_iff_tendsto_limit_law hX hZlaw).2 hν
  tfae_have 1 ↔ 3 :=
    (tendstoInDistribution_iff_tendsto_limit_law hX hZlaw).trans
      (ProbabilityMeasure.tendsto_iff_cdf_tendsto (νs := νs) (ν := ν))
  tfae_finish

end MeasureTheory
