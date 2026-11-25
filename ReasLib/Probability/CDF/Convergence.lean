module

public import ReasLib.MeasureTheory.Measure.Stieltjes.Quantile
public import ReasLib.Probability.CDF
public import ReasLib.Probability.CDF.Translation
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.Monotone

public section

open Filter MeasureTheory Set
open scoped Topology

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
