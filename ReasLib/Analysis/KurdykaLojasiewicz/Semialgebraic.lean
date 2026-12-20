/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Selection
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Function
import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer

public import ReasLib.Analysis.InnerProductSpace.CoordinateVariation
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.Curves
public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# The Kurdyka–Łojasiewicz inequality for semialgebraic objectives

An extended-real objective on finite-dimensional Euclidean space whose
finite graph is semialgebraic satisfies the Kurdyka–Łojasiewicz inequality
where its limiting subdifferential is nonempty. The module also gives the
inequality at every point of the effective domain for proper lower
semicontinuous semialgebraic objectives.

The construction uses semialgebraic selection of near-minimal Fréchet
subgradients along objective levels. Bounds on coordinate variation of
the selected curves yield a desingularizer.
-/

public section

open Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Near a finite noncritical point, limiting
subgradients at nearby objective values are uniformly bounded away from zero. -/
private lemma Subdifferential.existsInfEDistLowerBound {τ : E → EReal} {x : E}
    (hbot : τ x ≠ ⊥) (htop : τ x < ⊤) (hzero : 0 ∉ limiting τ x) :
    ∃ (U : Set E) (η r : ℝ), U ∈ 𝓝 x ∧ 0 < η ∧ 0 < r ∧
      ∀ y ∈ U, τ y ≠ ⊥ → τ y < ⊤ → (τ y).toReal - (τ x).toReal ∈ Set.Ioo 0 η →
        ENNReal.ofReal r ≤ Metric.infEDist 0 (limiting τ y) := by
  -- Separate the point `(x, τ x, 0)` from the closed, value-lifted subgradient graph.
  let C : Set (E × EReal × E) :=
    closure {q | q.2.1 = τ q.1 ∧ q.2.2 ∈ frechet τ q.1}
  have hmem {y : E} {v : E} : v ∈ limiting τ y ↔ (y, τ y, v) ∈ C := by
    simp only [limiting, Set.mem_ofPred_eq, C]
  have hC : Cᶜ ∈ 𝓝 (x, τ x, (0 : E)) :=
    isClosed_closure.isOpen_compl.mem_nhds (fun h ↦ hzero (hmem.mpr h))
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hC
  obtain ⟨V, hV, B, hB, hVB⟩ := mem_nhds_prod_iff.mp hW
  have hreal : ((↑) : ℝ → EReal) ⁻¹' V ∈ 𝓝 (τ x).toReal := by
    exact continuous_coe_real_ereal.continuousAt.preimage_mem_nhds
      (EReal.coe_toReal htop.ne hbot ▸ hV)
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.mp hreal
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨U, η, r, hU, hη, hr, ?_⟩
  -- The two balls control the value gap and the subgradient norm, respectively.
  intro y hy hybot hytop hs
  have hball : (τ y).toReal ∈ Metric.ball (τ x).toReal η := by
    simpa only [Metric.mem_ball, Real.dist_eq, abs_of_pos hs.1] using hs.2
  have hyV : τ y ∈ V := by
    have hv := hηV hball
    simpa only [Set.mem_preimage, EReal.coe_toReal hytop.ne hybot] using hv
  refine Metric.le_infEDist.mpr fun v hv ↦ ?_
  rw [edist_comm, edist_dist]
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hd ↦ ?_)
  have hvB : v ∈ B := hrB (Metric.mem_ball.mpr hd)
  exact (hUW ⟨hy, hVB ⟨hyV, hvB⟩⟩) (hmem.mp hv)

/-- The pointwise KL inequality holds at every
finite noncritical center, with a linear desingularizer. -/
private lemma KurdykaLojasiewicz.existsAtWithOfNoncritical {τ : E → EReal} {x : E}
    (hbot : τ x ≠ ⊥) (htop : τ x < ⊤) (hzero : 0 ∉ Subdifferential.limiting τ x) :
    ∃ φ, AtWith τ x φ := by
  -- Invert the positive distance bound to choose the slope.
  obtain ⟨U, η, r, hU, hη, hr, hbound⟩ := Subdifferential.existsInfEDistLowerBound hbot htop hzero
  have hinv := inv_pos.mpr hr
  refine ⟨fun s ↦ r⁻¹ * s, hbot, htop, η, U, EReal.coe_pos.mpr hη, hU,
    IsDesingularizingOn.linear_coe hinv, ?_⟩
  intro y hy hybot hytop s hs hsη
  have hdist := hbound y hy hybot hytop ⟨hs, EReal.coe_lt_coe_iff.mp hsη⟩
  calc
    1 = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul hinv.le, inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (deriv (fun t ↦ r⁻¹ * t) s) *
        Metric.infEDist 0 (Subdifferential.limiting τ y) := by
      rw [deriv_const_mul_id]
      exact mul_le_mul_right hdist _

/-- For a function that never takes the value
`⊥`, Fréchet support at a finite point can be tested on its real-valued graph. -/
private lemma Subdifferential.memFrechetAtReal_iff {τ : E → EReal} {y v : E} {a : ℝ}
    (hbot : ∀ z, τ z ≠ ⊥) (hy : τ y = (a : EReal)) :
    v ∈ frechet τ y ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : E, ‖z - y‖ < δ → ∀ b : ℝ, τ z = (b : EReal) →
        a + (⟪v, z - y⟫ - ε * ‖z - y‖) ≤ b := by
  rw [mem_frechet_iff]
  constructor
  · rintro ⟨_, _, h⟩ ε hε
    -- A ball contained in the eventual support set gives a real test radius.
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h ε hε)
    refine ⟨δ, hδ, fun z hz b hb ↦ ?_⟩
    have hsupport := hball (Metric.mem_ball.mpr (dist_eq_norm z y ▸ hz))
    rw [Set.mem_ofPred_eq, hy, hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsupport
    exact hsupport
  · intro h
    refine ⟨hbot y, hy ▸ EReal.coe_lt_top a, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, htest⟩ := h ε hε
    filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
    -- At `⊤` the support inequality is automatic; otherwise use the real chart.
    by_cases htop : τ z = ⊤
    · rw [htop]
      exact le_top
    · rw [hy, ← EReal.coe_add, ← EReal.coe_toReal htop (hbot z), EReal.coe_le_coe_iff]
      exact htest z (dist_eq_norm z y ▸ Metric.mem_ball.mp hz) (τ z).toReal
        (EReal.coe_toReal htop (hbot z)).symm

/-- Along a differentiable curve with affine
unit-speed objective values, every Fréchet subgradient pairs to one with its velocity. -/
private lemma Subdifferential.innerDerivEqOfFrechet {τ : E → EReal} {γ : ℝ → E}
    {t a : ℝ} {w v : E} (hγ : HasDerivAt γ w t)
    (hvalue : ∀ᶠ s in 𝓝 t, τ (γ s) = ((a + s : ℝ) : EReal))
    (hv : v ∈ frechet τ (γ t)) : ⟪v, w⟫ = 1 := by
  obtain ⟨_, _, hsupport⟩ := mem_frechet_iff.mp hv
  have hquot (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s in 𝓝 t,
        (s - t) * ⟪v, slope γ t s⟫ - ε * (|s - t| * ‖slope γ t s‖) ≤ s - t := by
    -- Pull the lower support back to the curve and express increments by slopes.
    filter_upwards [hvalue, hγ.continuousAt.tendsto.eventually (hsupport ε hε)] with s hs h
    rw [hvalue.self_of_nhds, hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    have hinc : (s - t) • slope γ t s = γ s - γ t := sub_smul_slope γ t s
    rw [← hinc, real_inner_smul_right, norm_smul, Real.norm_eq_abs] at h
    linarith
  have hbounds (ε : ℝ) (hε : 0 < ε) :
      ⟪v, w⟫ - ε * ‖w‖ ≤ 1 ∧ 1 ≤ ⟪v, w⟫ + ε * ‖w‖ := by
    -- Dividing on the two sides reverses the inequality on the left of t.
    obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hγ
    have hInner : Continuous fun z : E ↦ ⟪v, z⟫ := continuous_const.inner continuous_id
    constructor
    · refine le_of_tendsto ((hInner.continuousAt.tendsto.comp hright).sub
        (tendsto_const_nhds.mul hright.norm)) ?_
      filter_upwards [(hquot ε hε).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s := Set.Ioi t)] with s h hs
      have hd : 0 < s - t := sub_pos.mpr hs
      rw [abs_of_pos hd, mul_left_comm ε (s - t), ← mul_sub] at h
      exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) hd
    · refine ge_of_tendsto ((hInner.continuousAt.tendsto.comp hleft).add
        (tendsto_const_nhds.mul hleft.norm)) ?_
      filter_upwards [(hquot ε hε).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s := Set.Iio t)] with s h hs
      have hd : s - t < 0 := sub_neg.mpr hs
      rw [abs_of_neg hd] at h
      have hmul : (s - t) * (⟪v, slope γ t s⟫ + ε * ‖slope γ t s‖) ≤ (s - t) * 1 := by
        rw [mul_add, mul_one]
        linarith only [h, mul_left_comm ε (s - t) ‖slope γ t s‖]
      exact (mul_le_mul_left_of_neg hd).mp hmul
  -- Send the support error to zero, using both one-sided slope bounds.
  have hlim : Tendsto (fun ε : ℝ ↦ ε * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [id_eq, zero_mul] using hid.mul_const ‖w‖
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin (s := Set.Ioi 0)
  refine le_antisymm ?_ ?_
  · have h := tendsto_const_nhds (x := ⟪v, w⟫) |>.sub hlim
    rw [sub_zero] at h
    exact le_of_tendsto h (he.mono fun ε hε ↦ (hbounds ε hε).1)
  · have h := tendsto_const_nhds (x := ⟪v, w⟫) |>.add hlim
    rw [add_zero] at h
    exact ge_of_tendsto h (he.mono fun ε hε ↦ (hbounds ε hε).2)

/-- A Fréchet slope bound on an open neighborhood
and an open level window implies the KL inequality with the same desingularizer. -/
lemma KurdykaLojasiewicz.atWithOfFrechetBound {τ : E → EReal} {x : E}
    {φ : ℝ → ℝ} {η : ℝ} {U : Set E} (hbot : τ x ≠ ⊥) (htop : τ x < ⊤)
    (hη : 0 < η) (hU : IsOpen U) (hx : x ∈ U) (hφ : IsDesingularizingOn (η : EReal) φ)
    (hbound : ∀ y ∈ U, (τ y).toReal - (τ x).toReal ∈ Set.Ioo 0 η →
      ∀ v ∈ Subdifferential.frechet τ y, 1 ≤ deriv φ ((τ y).toReal - (τ x).toReal) * ‖v‖) :
    AtWith τ x φ := by
  refine ⟨hbot, htop, η, U, EReal.coe_pos.mpr hη, hU.mem_nhds hx, hφ, ?_⟩
  intro y hy hybot hytop s hs hsη
  have hsI : s ∈ Set.Ioo 0 η := ⟨hs, EReal.coe_lt_coe_iff.mp hsη⟩
  obtain ⟨_, _, _, _, hdiff, hpositive⟩ := hφ
  have hC : ContDiffOn ℝ 1 φ (Set.Ioo 0 η) := by
    simpa only [Set.Ioo, EReal.coe_lt_coe_iff] using hdiff
  have hd := (hC.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
    (isOpen_Ioo.mem_nhds hsI)
  have hpos : 0 < deriv φ s := hpositive s ⟨hs, hsη⟩
  -- It suffices to lower-bound the distance to each limiting vector by the reciprocal slope.
  have hdist : ENNReal.ofReal (deriv φ s)⁻¹ ≤ Metric.infEDist 0 (Subdifferential.limiting τ y) := by
    refine Metric.le_infEDist.mpr fun v hv ↦ ?_
    obtain ⟨points, vectors, hfr, hyseq, hτseq, hvseq⟩ := Subdifferential.mem_limiting_iff.mp hv
    have hgap : Tendsto (fun k ↦ (τ (points k)).toReal - (τ x).toReal) atTop (𝓝 s) :=
      ((EReal.tendsto_toReal hytop.ne hybot).comp hτseq).sub_const _
    have hmul : 1 ≤ deriv φ s * ‖v‖ := by
      -- The simultaneous value and point limits keep the approximants in the open windows.
      refine ge_of_tendsto ((hd.tendsto.comp hgap).mul hvseq.norm) ?_
      filter_upwards [hyseq.eventually (hU.mem_nhds hy), hgap.eventually (isOpen_Ioo.mem_nhds hsI)]
        with k hkU hkGap
      exact hbound (points k) hkU hkGap (vectors k) (hfr k)
    rw [edist_comm, edist_dist, dist_zero_right]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← one_div, div_le_iff₀ hpos, mul_comm]
    exact hmul
  calc
    1 = ENNReal.ofReal (deriv φ s) * ENNReal.ofReal (deriv φ s)⁻¹ := by
      rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
    _ ≤ _ := mul_le_mul_right hdist _

/-- An approximate minimum-norm Fréchet selection
and a concave primitive controlling its spatial speed yield KL at the center. -/
private lemma KurdykaLojasiewicz.existsAtWithOfNearMinimalFrechetCurve
    {τ : E → EReal} {x : E} {η : ℝ} {U : Set E} {γ v : ℝ → E} {ψ : ℝ → ℝ}
    (hbot : τ x ≠ ⊥) (htop : τ x < ⊤) (hη : 0 < η) (hU : IsOpen U) (hx : x ∈ U)
    (hγ : DifferentiableOn ℝ γ (Set.Ioo 0 η))
    (hlevel : ∀ t ∈ Set.Ioo 0 η, τ (γ t) = (((τ x).toReal + t : ℝ) : EReal))
    (hfr : ∀ t ∈ Set.Ioo 0 η, v t ∈ Subdifferential.frechet τ (γ t))
    (hnear : ∀ t ∈ Set.Ioo 0 η, ∀ y ∈ U, (τ y).toReal - (τ x).toReal = t →
      ∀ w ∈ Subdifferential.frechet τ y, ‖v t‖ ≤ ‖w‖ + t)
    (hψ : IsDesingularizingOn (η : EReal) ψ)
    (hspeed : ∀ t ∈ Set.Ioo 0 η, ‖deriv γ t‖ ≤ deriv ψ t)
    (hsmall : ∀ t ∈ Set.Ioo 0 η, t * deriv ψ t ≤ ψ t) : ∃ φ, AtWith τ x φ := by
  obtain ⟨hzero, hnonneg, hcont, hconcave, hdiff, hpos⟩ := hψ
  have hC : ContinuousOn ψ (Set.Ico 0 η) := by
    simpa only [Set.Ico, EReal.coe_lt_coe_iff] using hcont
  -- Continuity at zero makes the error in the approximate minimizer absorbable.
  have hhalf : ∀ᶠ s in 𝓝[Set.Ico 0 η] (0 : ℝ), ψ s < 1 / 2 :=
    (hC 0 ⟨le_rfl, hη⟩).eventually (Iio_mem_nhds (hzero.symm ▸ half_pos zero_lt_one))
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hhalf
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨fun t ↦ 2 * ψ t, atWithOfFrechetBound hbot htop (lt_min hη hδ) hU hx ?_ ?_⟩
  · -- Scaling preserves admissibility; restriction only changes the right endpoint.
    have hclosed : {s : ℝ | 0 ≤ s ∧ (s : EReal) < (min η δ : ℝ)} ⊆
        {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} := fun s hs ↦
      ⟨hs.1, hs.2.trans_le (EReal.coe_le_coe_iff.mpr (min_le_left _ _))⟩
    have hopen : {s : ℝ | 0 < s ∧ (s : EReal) < (min η δ : ℝ)} ⊆
        {s : ℝ | 0 < s ∧ (s : EReal) < η} := fun s hs ↦
      ⟨hs.1, hs.2.trans_le (EReal.coe_le_coe_iff.mpr (min_le_left _ _))⟩
    refine ⟨?_, fun s hs ↦ mul_nonneg zero_le_two (hnonneg s (hclosed hs)),
      continuousOn_const.mul (hcont.mono hclosed), ?_,
      contDiffOn_const.mul (hdiff.mono hopen), ?_⟩
    · simpa only [mul_zero] using congrArg (fun r : ℝ ↦ 2 * r) hzero
    · have hconv : Convex ℝ {s : ℝ | 0 ≤ s ∧ (s : EReal) < (min η δ : ℝ)} := by
        simpa only [Set.Ico, EReal.coe_lt_coe_iff] using convex_Ico (0 : ℝ) (min η δ)
      exact (hconcave.subset hclosed hconv).smul zero_le_two
    · intro s hs
      rw [deriv_const_mul_field]
      exact mul_pos zero_lt_two (hpos s (hopen hs))
  · intro y hy ht w hw
    let t := (τ y).toReal - (τ x).toReal
    have htη : t ∈ Set.Ioo 0 η := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have htd : t < δ := ht.2.trans_le (min_le_right η δ)
    have htδ : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htη.1] using htd
    have hψt : ψ t < 1 / 2 := hsub ⟨hball htδ, htη.1.le, htη.2⟩
    have hγt := (hγ t htη).differentiableAt (isOpen_Ioo.mem_nhds htη)
    have htEv : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo 0 η := isOpen_Ioo.mem_nhds htη
    have hval : ∀ᶠ s in 𝓝 t, τ (γ s) = (((τ x).toReal + s : ℝ) : EReal) := htEv.mono hlevel
    -- The curve identity and Cauchy–Schwarz turn a speed bound into a norm bound.
    have hinner := Subdifferential.innerDerivEqOfFrechet hγt.hasDerivAt hval (hfr t htη)
    have hprod : 1 ≤ (‖w‖ + t) * deriv ψ t := calc
      1 = ⟪v t, deriv γ t⟫ := hinner.symm
      _ ≤ ‖v t‖ * ‖deriv γ t‖ := real_inner_le_norm _ _
      _ ≤ ‖v t‖ * deriv ψ t := mul_le_mul_of_nonneg_left (hspeed t htη) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hnear t htη y hy rfl w hw)
        ((norm_nonneg _).trans (hspeed t htη))
    rw [deriv_const_mul_field]
    linarith only [hprod, hψt, hsmall t htη, add_mul ‖w‖ t (deriv ψ t),
      mul_comm ‖w‖ (deriv ψ t), mul_assoc (2 : ℝ) (deriv ψ t) ‖w‖]

/-- A smooth coordinate with nonnegative derivative
and a lower bound has a continuous displacement from its right limit at zero. -/
private lemma existsOrientedDisplacement {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : ContDiffOn ℝ 1 f (Set.Ioo 0 η)) (hbdd : BddBelow (f '' Set.Ioo 0 η))
    (hpos : ∀ s ∈ Set.Ioo 0 η, 0 ≤ deriv f s) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ s ∈ Set.Ico 0 η, 0 ≤ g s) ∧
      ContinuousOn g (Set.Ico 0 η) ∧ ContDiffOn ℝ 1 g (Set.Ioo 0 η) ∧
      ∀ s ∈ Set.Ioo 0 η, deriv g s = deriv f s := by
  classical
  -- Monotonicity supplies a finite right limit; subtract it and fill in the endpoint.
  have hmono : MonotoneOn f (Set.Ioo 0 η) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hf.continuousOn ?_ ?_
    · rw [interior_Ioo]
      exact hf.differentiableOn one_ne_zero
    · rwa [interior_Ioo]
  let L := sInf (f '' Set.Ioo 0 η)
  let g := Function.update (fun s ↦ f s - L) 0 0
  have hg0 : g 0 = 0 := Function.update_self ..
  have hg (s : ℝ) (hs : s ≠ 0) : g s = f s - L := Function.update_of_ne hs ..
  have hEq (s : ℝ) (hs : s ∈ Set.Ioo 0 η) : g =ᶠ[𝓝 s] fun r ↦ f r - L := by
    filter_upwards [Ioi_mem_nhds hs.1] with r hr
    exact hg r (ne_of_gt hr)
  have hdiff (s : ℝ) (hs : s ∈ Set.Ioo 0 η) : ContDiffAt ℝ 1 g s := by
    exact (((hf s hs).contDiffAt (isOpen_Ioo.mem_nhds hs)).sub
      contDiffAt_const).congr_of_eventuallyEq (hEq s hs)
  refine ⟨g, hg0, ?_, ?_, fun s hs ↦ (hdiff s hs).contDiffWithinAt, ?_⟩
  · intro s hs
    rcases hs.1.eq_or_lt with heq | hlt
    · subst s
      exact hg0.ge
    · rw [hg s (ne_of_gt hlt)]
      exact sub_nonneg.mpr (csInf_le hbdd (Set.mem_image_of_mem _ ⟨hlt, hs.2⟩))
  · intro s hs
    rcases hs.1.eq_or_lt with heq | hlt
    · subst s
      rw [continuousWithinAt_update_same, Set.Ico_sdiff_left, nhdsWithin_Ioo_eq_nhdsGT hη]
      have hlim : Tendsto f (𝓝[>] 0) (𝓝 L) :=
        hmono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr hη) hbdd
      simpa only [sub_self] using hlim.sub_const L
    · exact (hdiff s ⟨hlt, hs.2⟩).continuousAt.continuousWithinAt
  · intro s hs
    -- The endpoint update does not affect derivatives at positive parameters.
    have hf' := ((hf.differentiableOn one_ne_zero s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    exact ((hf'.sub_const L).congr_of_eventuallyEq (hEq s hs)).deriv

/-- A regular scalar coordinate has a
nonnegative, continuous primitive majorizing its absolute derivative. -/
private lemma existsScalarSpeedMajorant {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : ContDiffOn ℝ 1 f (Set.Ioo 0 η)) (hbdd : Bornology.IsBounded (f '' Set.Ioo 0 η))
    (hsign : (∀ s ∈ Set.Ioo 0 η, 0 ≤ deriv f s) ∨ (∀ s ∈ Set.Ioo 0 η, deriv f s ≤ 0))
    (hmono : MonotoneOn (fun s ↦ |deriv f s|) (Set.Ioo 0 η) ∨
      AntitoneOn (fun s ↦ |deriv f s|) (Set.Ioo 0 η)) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ s ∈ Set.Ico 0 (η / 2), 0 ≤ g s) ∧
      ContinuousOn g (Set.Ico 0 (η / 2)) ∧ ContDiffOn ℝ 1 g (Set.Ioo 0 (η / 2)) ∧
      AntitoneOn (deriv g) (Set.Ioo 0 (η / 2)) ∧
      ∀ s ∈ Set.Ioo 0 (η / 2), |deriv f s| ≤ deriv g s := by
  have hsub : Set.Ioo 0 (η / 2) ⊆ Set.Ioo 0 η := Set.Ioo_subset_Ioo_right (half_le_self hη.le)
  have hsub' : Set.Ico 0 (η / 2) ⊆ Set.Ico 0 η := Set.Ico_subset_Ico_right (half_le_self hη.le)
  rcases hmono with hinc | hdec
  · -- When the speed increases, its interior sample gives a linear majorant.
    let C := |deriv f (η / 2)|
    refine ⟨fun s ↦ C * s, mul_zero _, fun s hs ↦ mul_nonneg (abs_nonneg _) hs.1,
      continuousOn_const.mul continuousOn_id, contDiffOn_const.mul contDiffOn_id, ?_, ?_⟩
    · simp only [deriv_const_mul_id']
      exact antitoneOn_const
    · intro s hs
      rw [deriv_const_mul_id]
      exact hinc (hsub hs) ⟨half_pos hη, half_lt_self hη⟩ hs.2.le
  · -- A falling speed is the derivative of the displacement in the increasing orientation.
    obtain ⟨F, hF, hFbdd, hFderiv⟩ : ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Set.Ioo 0 η) ∧
        BddBelow (F '' Set.Ioo 0 η) ∧ ∀ s ∈ Set.Ioo 0 η, deriv F s = |deriv f s| := by
      rcases hsign with hp | hn
      · exact ⟨f, hf, hbdd.bddBelow, fun s hs ↦ (abs_of_nonneg (hp s hs)).symm⟩
      · refine ⟨-f, hf.neg, ?_, fun s hs ↦ ?_⟩
        · obtain ⟨M, hM⟩ := hbdd.bddAbove
          refine ⟨-M, ?_⟩
          rintro _ ⟨s, hs, rfl⟩
          exact neg_le_neg (hM (Set.mem_image_of_mem f hs))
        · rw [deriv.neg, abs_of_nonpos (hn s hs)]
    obtain ⟨g, hg0, hgpos, hgcont, hgdiff, hgderiv⟩ :=
      existsOrientedDisplacement hη hF hFbdd (fun s hs ↦ (hFderiv s hs).symm ▸ abs_nonneg _)
    have heq (s : ℝ) (hs : s ∈ Set.Ioo 0 (η / 2)) : deriv g s = |deriv f s| :=
      (hgderiv s (hsub hs)).trans (hFderiv s (hsub hs))
    refine ⟨g, hg0, fun s hs ↦ hgpos s (hsub' hs), hgcont.mono hsub', hgdiff.mono hsub, ?_,
      fun s hs ↦ (heq s hs).ge⟩
    intro s hs t ht hst
    rw [heq s hs, heq t ht]
    exact hdec (hsub hs) (hsub ht) hst

/-- Summing the scalar speed majorants with a
linear term gives an admissible desingularizer for a regular Euclidean curve. -/
private lemma KurdykaLojasiewicz.existsDesingularizerMajorizingSpeed {ι : Type*} [Fintype ι]
    {γ : ℝ → EuclideanSpace ℝ ι} {η : ℝ} (hη : 0 < η)
    (hγ : ContDiffOn ℝ 1 γ (Set.Ioo 0 η))
    (hbdd : ∀ i, Bornology.IsBounded ((fun t ↦ γ t i) '' Set.Ioo 0 η))
    (hsign : ∀ i, (∀ s ∈ Set.Ioo 0 η, 0 ≤ deriv (fun t ↦ γ t i) s) ∨
      (∀ s ∈ Set.Ioo 0 η, deriv (fun t ↦ γ t i) s ≤ 0))
    (hmono : ∀ i, MonotoneOn (fun s ↦ |deriv (fun t ↦ γ t i) s|) (Set.Ioo 0 η) ∨
      AntitoneOn (fun s ↦ |deriv (fun t ↦ γ t i) s|) (Set.Ioo 0 η)) :
    ∃ ψ : ℝ → ℝ, IsDesingularizingOn ((η / 2 : ℝ) : EReal) ψ ∧
      ∀ t ∈ Set.Ioo 0 (η / 2), ‖deriv γ t‖ ≤ deriv ψ t ∧ t * deriv ψ t ≤ ψ t := by
  classical
  -- Project the smooth curve and choose a speed majorant for each coordinate.
  let proj (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι ↦ ℝ) i
  have hc (i : ι) : ContDiffOn ℝ 1 (fun t ↦ γ t i) (Set.Ioo 0 η) :=
    (proj i).contDiff.comp_contDiffOn hγ
  choose g hg0 hgpos hgcont hgdiff hganti hgle using
    fun i ↦ existsScalarSpeedMajorant hη (hc i) (hbdd i) (hsign i) (hmono i)
  let ψ := fun s ↦ s + ∑ i, g i s
  have hzero : ψ 0 = 0 := by simp only [ψ, hg0, Finset.sum_const_zero, add_zero]
  have hcont : ContinuousOn ψ (Set.Ico 0 (η / 2)) :=
    continuousOn_id.add (continuousOn_finsetSum _ fun i _ ↦ hgcont i)
  have hdiff : ContDiffOn ℝ 1 ψ (Set.Ioo 0 (η / 2)) :=
    contDiffOn_id.add (ContDiffOn.sum fun i _ ↦ hgdiff i)
  have hd (s : ℝ) (hs : s ∈ Set.Ioo 0 (η / 2)) : deriv ψ s = 1 + ∑ i, deriv (g i) s := by
    have d (i : ι) := ((hgdiff i).differentiableOn one_ne_zero s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs)
    exact ((hasDerivAt_id s).fun_add
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (d i).hasDerivAt)).deriv
  have hanti : AntitoneOn (deriv ψ) (Set.Ioo 0 (η / 2)) := by
    intro s hs t ht hst
    rw [hd s hs, hd t ht]
    exact add_le_add_right (Finset.sum_le_sum fun i _ ↦ hganti i hs ht hst) _
  have hconcave : ConcaveOn ℝ (Set.Ico 0 (η / 2)) ψ := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ico _ _) hcont ?_ ?_
    · simpa only [interior_Ico] using hdiff.differentiableOn one_ne_zero
    · rwa [interior_Ico]
  refine ⟨ψ, ?_, ?_⟩
  · simp only [IsDesingularizingOn, EReal.coe_lt_coe_iff]
    refine ⟨hzero, fun s hs ↦ add_nonneg hs.1 (Finset.sum_nonneg fun i _ ↦ hgpos i s hs),
      hcont, hconcave, hdiff, fun s hs ↦ ?_⟩
    rw [hd s hs]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ ↦ (abs_nonneg _).trans (hgle i s hs))
  · intro t ht
    have ht' : t ∈ Set.Ioo 0 η := ⟨ht.1, ht.2.trans (half_lt_self hη)⟩
    have hproj (i : ι) : deriv (fun s ↦ γ s i) t = deriv γ t i :=
      ((proj i).hasFDerivAt.comp_hasDerivAt t
        ((hγ.differentiableOn one_ne_zero t ht').differentiableAt
          (isOpen_Ioo.mem_nhds ht')).hasDerivAt).deriv
    constructor
    · -- The triangle inequality bounds Euclidean speed by the sum of coordinate speeds.
      have hnorm (w : EuclideanSpace ℝ ι) : ‖w‖ ≤ ∑ i, |w i| := calc
        ‖w‖ = ‖∑ i, w i • EuclideanSpace.basisFun ι ℝ i‖ :=
          congrArg norm ((EuclideanSpace.basisFun ι ℝ).sum_repr w).symm
        _ ≤ ∑ i, ‖w i • EuclideanSpace.basisFun ι ℝ i‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_smul, (EuclideanSpace.basisFun ι ℝ).norm_eq_one,
          mul_one, Real.norm_eq_abs]
      calc
        ‖deriv γ t‖ ≤ ∑ i, |deriv γ t i| := hnorm _
        _ ≤ ∑ i, deriv (g i) t := Finset.sum_le_sum fun i _ ↦ (hproj i) ▸ hgle i t ht
        _ ≤ deriv ψ t := by rw [hd t ht]; exact le_add_of_nonneg_left zero_le_one
    · -- Mean value on [0,t] and the falling derivative give the error control.
      have hs : Set.Icc 0 t ⊆ Set.Ico 0 (η / 2) := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hs' : Set.Ioo 0 t ⊆ Set.Ioo 0 (η / 2) := Set.Ioo_subset_Ioo_right ht.2.le
      obtain ⟨c, hc, hψc⟩ := exists_deriv_eq_slope ψ ht.1 (hcont.mono hs)
        ((hdiff.differentiableOn one_ne_zero).mono hs')
      have hle := hanti (hs' hc) ht hc.2.le
      rw [hψc, hzero, sub_zero, sub_zero] at hle
      exact mul_comm t (deriv ψ t) ▸ (le_div_iff₀ ht.1).mp hle

/-- The real Fréchet test in Euclidean coordinates
requires only polynomial inequalities and finite graph values. -/
private lemma Subdifferential.mem_frechetEuclideanLift_iff {ι : Type*} [Fintype ι]
    {σ : EuclideanSpace ℝ ι → WithTop ℝ} {x v : EuclideanSpace ℝ ι} {a : ℝ}
    (hx : σ x = (a : WithTop ℝ)) :
    v ∈ frechet ((WithBot.some ∘ σ) : EuclideanSpace ℝ ι → EReal) x ↔
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (y : EuclideanSpace ℝ ι) (n : ℝ),
        0 ≤ n → n ^ 2 = ∑ i, (y i - x i) ^ 2 → n < r →
        ∀ b : ℝ, σ y = (b : WithTop ℝ) → a + (∑ i, v i * (y i - x i)) - ε * n ≤ b := by
  -- The nonnegative solution of the quadratic equation is the distance.
  have hNorm (y : EuclideanSpace ℝ ι) : ‖y - x‖ ^ 2 = ∑ i, (y i - x i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq (y - x)
  have hInner (y : EuclideanSpace ℝ ι) : ⟪v, y - x⟫ = ∑ i, v i * (y i - x i) := by
    simp only [PiLp.inner_apply, Real.inner_apply, PiLp.sub_apply]
  refine (mem_frechet_finite_support_iff hx).trans ?_
  constructor
  · intro h ε hε
    obtain ⟨r, hr, hSupport⟩ := h ε hε
    refine ⟨r, hr, fun y n hn hnSq hnr b hb ↦ ?_⟩
    have hnEq : n = ‖y - x‖ := (sq_eq_sq₀ hn (norm_nonneg _)).mp (hnSq.trans (hNorm y).symm)
    rw [hnEq, ← hInner, add_sub_assoc]
    exact hSupport y b hb (by simpa only [dist_eq_norm, ← hnEq] using hnr)
  · intro h ε hε
    -- Test the polynomial predicate at the actual norm of each displacement.
    obtain ⟨r, hr, hSupport⟩ := h ε hε
    refine ⟨r, hr, fun y b hb hy ↦ ?_⟩
    rw [hInner, ← add_sub_assoc]
    exact hSupport y ‖y - x‖ (norm_nonneg _) (hNorm y) (dist_eq_norm y x ▸ hy) b hb

namespace Set

/-- Imposing a finite objective value that is itself
given by a polynomial preserves semialgebraicity. -/
private lemma isSemialgebraicFiniteValue {ι : Type*} [Finite ι] {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2))
    (position : Fin d → MvPolynomial ι ℝ) (value : MvPolynomial ι ℝ) :
    {z | σ (WithLp.toLp 2 (fun i ↦ MvPolynomial.eval z (position i))) =
      (MvPolynomial.eval z value : WithTop ℝ)}.isSemialgebraic := by
  -- Substitute the position and value polynomials into the finite graph.
  convert isSemialgebraic_preimage_polynomial (Function.isSemialgebraic_iff.mp hσ)
    (fun i ↦ i.elim value position) using 1
  ext z
  simp only [mem_ofPred_eq, mem_preimage, Function.mem_finiteGraph, Function.comp_def,
    Option.elim_none, Option.elim_some]

/-- The inner Fréchet support test (at a specified
tolerance and radius) is semialgebraic for polynomial position, vector and value data. -/
private lemma isSemialgebraicFrechetSupport {ι : Type*} [Finite ι] {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2))
    (position vector : Fin d → MvPolynomial ι ℝ) (value tolerance radius : MvPolynomial ι ℝ) :
    {z | ∀ (y : Fin d → ℝ) (n : ℝ), 0 ≤ n →
      n ^ 2 = ∑ i, (y i - MvPolynomial.eval z (position i)) ^ 2 →
      n < MvPolynomial.eval z radius →
      ∀ b : ℝ, σ (WithLp.toLp 2 y) = (b : WithTop ℝ) →
        MvPolynomial.eval z value + (∑ i, MvPolynomial.eval z (vector i) *
          (y i - MvPolynomial.eval z (position i))) - MvPolynomial.eval z tolerance * n ≤ b
      }.isSemialgebraic := by
  classical
  -- One block contains the comparison point, its distance and its finite value.
  let κ := Fin d ⊕ Bool
  let lift : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial (ι ⊕ κ) ℝ := MvPolynomial.rename Sum.inl
  let Y (i : Fin d) : MvPolynomial (ι ⊕ κ) ℝ := MvPolynomial.X (Sum.inr (Sum.inl i))
  let n : MvPolynomial (ι ⊕ κ) ℝ := MvPolynomial.X (Sum.inr (Sum.inr false))
  let b : MvPolynomial (ι ⊕ κ) ℝ := MvPolynomial.X (Sum.inr (Sum.inr true))
  let diff (i : Fin d) := Y i - lift (position i)
  have hTest := isSemialgebraic_binary (isSemialgebraicEval_le 0 n)
    (isSemialgebraic_binary (isSemialgebraicEval_eq (n ^ 2) (∑ i, diff i ^ 2))
      (isSemialgebraic_binary (isSemialgebraicEval_lt n (lift radius))
        (isSemialgebraic_binary (isSemialgebraicFiniteValue hσ Y b)
          (isSemialgebraicEval_le
            (lift value + (∑ i, lift (vector i) * diff i) - lift tolerance * n) b)
          (fun finite bound ↦ finite → bound)) (fun small bound ↦ small → bound))
      (fun squared bound ↦ squared → bound)) (fun nonneg bound ↦ nonneg → bound)
  have hQuant := isSemialgebraic_forall_block hTest
  -- Split and combine witnesses in the normal-form statement of the support test.
  convert hQuant using 1
  ext z
  simp only [mem_ofPred_eq, map_zero, map_sub, map_pow, map_add, map_mul, map_sum,
    diff, lift, Y, n, b, MvPolynomial.eval_rename, MvPolynomial.eval_X,
    Sum.elim_inr, Function.comp_def, Sum.elim_inl]
  constructor
  · intro h w hn hs hr hb
    exact h (fun i ↦ w (Sum.inl i)) (w (Sum.inr false)) hn hs hr (w (Sum.inr true)) hb
  · intro h y n hn hs hr b hb
    exact h (Sum.elim y (fun j ↦ if j then b else n)) hn hs hr hb

/-- At a prescribed finite graph value, the Fréchet
subgradient relation is semialgebraic under polynomial substitution. -/
private lemma isSemialgebraicFrechetAtValue {ι : Type*} [Finite ι] {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2))
    (position vector : Fin d → MvPolynomial ι ℝ) (value : MvPolynomial ι ℝ) :
    {z | σ (WithLp.toLp 2 (fun i ↦ MvPolynomial.eval z (position i))) =
        (MvPolynomial.eval z value : WithTop ℝ) ∧
      WithLp.toLp 2 (fun i ↦ MvPolynomial.eval z (vector i)) ∈ Subdifferential.frechet
        (WithBot.some ∘ σ) (WithLp.toLp 2 (fun i ↦ MvPolynomial.eval z (position i)))
      }.isSemialgebraic := by
  let support (z : ι → ℝ) (ε r : ℝ) := ∀ (y : Fin d → ℝ) (n : ℝ), 0 ≤ n →
    n ^ 2 = ∑ i, (y i - MvPolynomial.eval z (position i)) ^ 2 → n < r →
    ∀ b : ℝ, σ (WithLp.toLp 2 y) = (b : WithTop ℝ) →
      MvPolynomial.eval z value + (∑ i, MvPolynomial.eval z (vector i) *
        (y i - MvPolynomial.eval z (position i))) - ε * n ≤ b
  let ρ := (ι ⊕ Unit) ⊕ Unit
  let lift : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ρ ℝ := MvPolynomial.rename (Sum.inl ∘ Sum.inl)
  let ε : MvPolynomial ρ ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let r : MvPolynomial ρ ℝ := MvPolynomial.X (Sum.inr ())
  -- Quantify the positive radius, then require a radius for every positive tolerance.
  have hInner : {z : ρ → ℝ |
      support ((z ∘ Sum.inl) ∘ Sum.inl) (z (Sum.inl (Sum.inr ()))) (z (Sum.inr ()))
      }.isSemialgebraic := by
    simpa only [support, Function.comp_apply, lift, ε, r, MvPolynomial.eval_rename, MvPolynomial.eval_X,
      Function.comp_assoc] using isSemialgebraicFrechetSupport hσ
        (lift ∘ position) (lift ∘ vector) (lift value) ε r
  have hr : {w : ι ⊕ Unit → ℝ | ∃ s > (0 : ℝ), support (w ∘ Sum.inl) (w (Sum.inr ())) s
      }.isSemialgebraic := by
    refine isSemialgebraicExistsScalar ?_
    have hPos : {z : ρ → ℝ | 0 < z (Sum.inr ())}.isSemialgebraic := by
      simpa only [r, map_zero, MvPolynomial.eval_X] using isSemialgebraicEval_lt 0 r
    exact isSemialgebraic_binary hPos hInner And
  have hOuter : {z | ∀ ε' > (0 : ℝ), ∃ r' > (0 : ℝ), support z ε' r'}.isSemialgebraic := by
    refine isSemialgebraicForallScalar ?_
    have hPos : {w : ι ⊕ Unit → ℝ | 0 < w (Sum.inr ())}.isSemialgebraic := by
      simpa only [map_zero, MvPolynomial.eval_X] using
        isSemialgebraicEval_lt 0 (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) ℝ)
    exact isSemialgebraic_binary hPos hr (fun pos test ↦ pos → test)
  -- At the prescribed graph value the quantified support test is Fréchet membership.
  convert isSemialgebraic_binary (isSemialgebraicFiniteValue hσ position value) hOuter And using 1
  ext z
  refine and_congr_right fun hz ↦ (Subdifferential.mem_frechetEuclideanLift_iff hz).trans ?_
  constructor
  · intro h e he
    obtain ⟨s, hs, hsupp⟩ := h e he
    exact ⟨s, hs, fun y ↦ hsupp (WithLp.toLp 2 y)⟩
  · intro h e he
    obtain ⟨s, hs, hsupp⟩ := h e he
    exact ⟨s, hs, fun y ↦ hsupp (WithLp.ofLp y)⟩

/-- The ball-constrained Fréchet relation at an affine
level, including the norm of the chosen vector, is semialgebraic. -/
lemma isSemialgebraicLevelNorm {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2))
    (x : EuclideanSpace ℝ (Fin d)) (a R : ℝ) (hR : 0 < R) :
    {z : Unit ⊕ (Fin d ⊕ (Fin d ⊕ Unit)) → ℝ |
      let y := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i)))
      let v := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inr (Sum.inl i))))
      y ∈ Metric.ball x R ∧ v ∈ Subdifferential.frechet (WithBot.some ∘ σ) y ∧
      σ y = ((a + z (Sum.inl ())) : WithTop ℝ) ∧ z (Sum.inr (Sum.inr (Sum.inr ()))) = ‖v‖
      }.isSemialgebraic := by
  classical
  let ι := Unit ⊕ (Fin d ⊕ (Fin d ⊕ Unit))
  let Y (i : Fin d) : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inr (Sum.inl i))
  let V (i : Fin d) : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl i)))
  let t : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inl ())
  let n : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))
  have hBall := isSemialgebraicEval_lt (∑ i, (Y i - MvPolynomial.C (x i)) ^ 2)
    (MvPolynomial.C (R ^ 2))
  have hNorm := isSemialgebraic_binary (isSemialgebraicEval_le 0 n)
    (isSemialgebraicEval_eq (n ^ 2) (∑ i, V i ^ 2)) And
  -- Combine polynomial constraints for the ball and the norm with the Fréchet relation.
  convert isSemialgebraic_binary hBall
    (isSemialgebraic_binary (isSemialgebraicFrechetAtValue hσ Y V (MvPolynomial.C a + t)) hNorm And)
    And using 1
  ext z
  simp only [mem_ofPred_eq, map_zero, map_sub, map_pow, map_add, map_sum,
    Y, V, t, n, MvPolynomial.eval_X, MvPolynomial.eval_C]
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i)))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inr (Sum.inl i))))
  have hSq (w : EuclideanSpace ℝ (Fin d)) := EuclideanSpace.real_norm_sq_eq w
  have hBallIff : y ∈ Metric.ball x R ↔ (∑ i, (y i - x i) ^ 2) < R ^ 2 := by
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg (y - x)) hR.le]
    rw [hSq (y - x)]
    simp only [PiLp.sub_apply]
  have hNormIff (s : ℝ) : s = ‖v‖ ↔ 0 ≤ s ∧ s ^ 2 = ∑ i, (v i) ^ 2 := by
    constructor
    · rintro rfl
      exact ⟨norm_nonneg _, hSq v⟩
    · rintro ⟨hs, hsq⟩
      exact (sq_eq_sq₀ hs (norm_nonneg _)).mp (hsq.trans (hSq v).symm)
  rw [hBallIff, hNormIff]
  constructor
  · rintro ⟨hball, hvector, hvalue, hnorm⟩
    refine ⟨hball, ⟨?_, hvector⟩, hnorm⟩
    rwa [WithTop.coe_add]
  · rintro ⟨hball, ⟨hvalue, hvector⟩, hnorm⟩
    exact ⟨hball, hvector, hvalue.trans (WithTop.coe_add _ _), hnorm⟩

/-- The tuples in a semialgebraic fiber whose cost
is less than every competing cost plus half the level form a semialgebraic relation. -/
private lemma isSemialgebraicNearFiber {κ : Type*} [Finite κ]
    {S : Set (Unit ⊕ κ → ℝ)} (hS : S.isSemialgebraic) (cost : κ) :
    {z | z ∈ S ∧ ∀ w : κ → ℝ, Sum.elim (z ∘ Sum.inl) w ∈ S →
      z (Sum.inr cost) < w cost + z (Sum.inl ()) / 2}.isSemialgebraic := by
  let ι := Unit ⊕ κ
  -- Pull the competing tuple back along the map keeping the original level coordinate.
  let proj : ι → ι ⊕ κ := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hCompete := isSemialgebraic_preimage_polynomial hS (MvPolynomial.X ∘ proj)
  let t : MvPolynomial (ι ⊕ κ) ℝ := MvPolynomial.X (Sum.inl (Sum.inl ()))
  let n : MvPolynomial (ι ⊕ κ) ℝ := MvPolynomial.X (Sum.inl (Sum.inr cost))
  let n' : MvPolynomial (ι ⊕ κ) ℝ := MvPolynomial.X (Sum.inr cost)
  have hBound := isSemialgebraicEval_lt n (n' + t * MvPolynomial.C (2⁻¹))
  have hAll := isSemialgebraic_forall_block
    (isSemialgebraic_binary hCompete hBound (fun competing bound ↦ competing → bound))
  -- After quantifying the competing block, the cost test is the required half-slack rule.
  have hCompare : {z : ι → ℝ | ∀ w : κ → ℝ, Sum.elim (z ∘ Sum.inl) w ∈ S →
      z (Sum.inr cost) < w cost + z (Sum.inl ()) / 2}.isSemialgebraic := by
    convert hAll using 1
    ext z
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, MvPolynomial.eval_X,
      map_add, map_mul, MvPolynomial.eval_C, t, n, n', Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv]
    have hProjection (w : κ → ℝ) : (fun i ↦ Sum.elim z w (proj i)) =
        Sum.elim (z ∘ Sum.inl) w := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => rfl
    constructor
    · intro h w hw
      exact h w (hProjection w ▸ hw)
    · intro h w hw
      exact h w ((hProjection w).symm ▸ hw)
  exact isSemialgebraic_binary hS hCompare And

/-- Cutting a cost-labeled relation at a
constant threshold preserves semialgebraicity. -/
private lemma isSemialgebraicCostBelow {κ : Type*} [Finite κ]
    {S : Set (Unit ⊕ κ → ℝ)} (hS : S.isSemialgebraic) (cost : κ) (threshold : ℝ) :
    {z | z ∈ S ∧ z (Sum.inr cost) < threshold}.isSemialgebraic := by
  -- The threshold is a single strict polynomial test.
  simpa only [mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_C] using
    isSemialgebraic_binary (P := fun z ↦ z ∈ S) hS (isSemialgebraicEval_lt
      (MvPolynomial.X (Sum.inr cost)) (MvPolynomial.C threshold)) And

end Set

/-- A finite-graph semialgebraic extended-real function on finite-dimensional Euclidean
space satisfies the Kurdyka–Łojasiewicz inequality at each point of its limiting
subdifferential domain. -/
theorem KurdykaLojasiewicz.isKL_of_semialgebraic {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2)) :
    KurdykaLojasiewicz.IsKL σ := by
  intro x hx
  obtain ⟨v, hv⟩ := hx
  have hfinite := (Subdifferential.mem_limitingOnDomain_iff.mp hv).1
  let τ : EuclideanSpace ℝ (Fin d) → EReal := WithBot.some ∘ σ
  obtain ⟨value, hvalueX⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hτx : τ x = (value : EReal) := congrArg WithBot.some hvalueX.symm
  have hbot : τ x ≠ ⊥ := hτx ▸ EReal.coe_ne_bot value
  have htop : τ x < ⊤ := hτx ▸ EReal.coe_lt_top value
  by_cases hcritical : 0 ∈ Subdifferential.limiting τ x
  case neg =>
    exact KurdykaLojasiewicz.existsAtWithOfNoncritical hbot htop hcritical
  let U := Metric.ball x 1
  let a := (τ x).toReal
  let candidate := fun (t : ℝ) y v ↦ y ∈ U ∧ τ y = ((a + t : ℝ) : EReal) ∧
    v ∈ Subdifferential.frechet τ y
  let norms := fun t ↦ insert (1 : ℝ) {r | ∃ y v, candidate t y v ∧ r = ‖v‖}
  let lower := fun t ↦ sInf (norms t)
  have hbdd (t : ℝ) : BddBelow (norms t) := by
    refine ⟨0, fun r hr ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨y, v, _, rfl⟩
    · exact zero_le_one
    · exact norm_nonneg _
  have hle (t : ℝ) {y v} (h : candidate t y v) : lower t ≤ ‖v‖ :=
    csInf_le (hbdd t) (Set.mem_insert_of_mem 1 ⟨y, v, h, rfl⟩)
  have happrox (t s : ℝ) (hs : 0 < s) (hsmall : lower t < 1) :
      ∃ y v, candidate t y v ∧ ‖v‖ < min 1 (lower t + s) := by
    -- The clipped infimum is approximable without assuming any minimizer exists.
    have hbelow : lower t < min 1 (lower t + s) := lt_min hsmall (lt_add_of_pos_right _ hs)
    obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty 1 _) hbelow
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨y, v, hv, rfl⟩
    · exact ((hlt.trans_le (min_le_left _ _)).false).elim
    · exact ⟨y, v, hv, hlt⟩
  let highLevels : Set (Unit → ℝ) := {s | lower (s ()) = 1}
  have hregular : highLevels.isSemialgebraic ∧
      ∀ η : ℝ, 0 < η → (∀ t ∈ Set.Ioo 0 η, ∃ y v,
        candidate t y v ∧ ‖v‖ < min 1 (lower t + t)) →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ γ v : ℝ → EuclideanSpace ℝ (Fin d),
        (∀ t ∈ Set.Ioo 0 δ, candidate t (γ t) (v t) ∧ ‖v t‖ < min 1 (lower t + t)) ∧
        ContDiffOn ℝ 1 γ (Set.Ioo 0 δ) ∧
        (∀ i, (∀ t ∈ Set.Ioo 0 δ, 0 ≤ deriv (fun s ↦ γ s i) t) ∨
          (∀ t ∈ Set.Ioo 0 δ, deriv (fun s ↦ γ s i) t ≤ 0)) ∧
        (∀ i, MonotoneOn (fun t ↦ |deriv (fun s ↦ γ s i) t|) (Set.Ioo 0 δ) ∨
          AntitoneOn (fun t ↦ |deriv (fun s ↦ γ s i) t|) (Set.Ioo 0 δ)) := by
    -- Encode the level, position, Fréchet vector and its norm in one relation.
    let index := Fin d
    let κ := index ⊕ (index ⊕ Unit)
    let pos (w : κ → ℝ) : EuclideanSpace ℝ index := WithLp.toLp 2 (w ∘ Sum.inl)
    let vec (w : κ → ℝ) : EuclideanSpace ℝ index := WithLp.toLp 2 (w ∘ (Sum.inr ∘ Sum.inl))
    let cost : κ := Sum.inr (Sum.inr ())
    let level : Set (Unit ⊕ κ → ℝ) := {z |
      candidate (z (Sum.inl ())) (pos (z ∘ Sum.inr)) (vec (z ∘ Sum.inr)) ∧
      z (Sum.inr cost) = ‖vec (z ∘ Sum.inr)‖}
    have hFiniteValue (y : EuclideanSpace ℝ index) (r : ℝ) :
        τ y = (r : EReal) ↔ σ y = (r : WithTop ℝ) := WithBot.coe_eq_coe
    have hLevel : level.isSemialgebraic := by
      convert Set.isSemialgebraicLevelNorm hσ x a 1 zero_lt_one using 1
      ext z
      simp only [level, Set.mem_ofPred_eq, candidate, pos, vec, cost,
        hFiniteValue, ← WithTop.coe_add]
      exact ⟨fun ⟨⟨hy, hval, hv⟩, hn⟩ ↦ ⟨hy, hv, hval, hn⟩,
        fun ⟨hy, hv, hval, hn⟩ ↦ ⟨⟨hy, hval, hv⟩, hn⟩⟩
    let pack (y v : EuclideanSpace ℝ index) := Sum.elim (WithLp.ofLp y)
      (Sum.elim (WithLp.ofLp v) (fun _ : Unit ↦ ‖v‖))
    have hPack (t : ℝ) {y v} (h : candidate t y v) :
        Sum.elim (fun _ : Unit ↦ t) (pack y v) ∈ level := by
      suffices hmem : candidate t y v ∧ ‖v‖ = ‖v‖ from hmem
      exact ⟨h, rfl⟩
    have hBelow (t : ℝ) : lower t ≤ 1 := csInf_le (hbdd t) (Set.mem_insert _ _)
    constructor
    · -- A level is high exactly when no candidate norm is strictly below one.
      have hProjected := Set.isSemialgebraic_exists_block
        (Set.isSemialgebraicCostBelow hLevel cost 1)
      convert Set.isSemialgebraic_compl hProjected using 1
      ext z
      refine ⟨fun he ⟨w, hw, hn⟩ ↦ ?_, fun h ↦ ?_⟩
      · have h := hle (z ()) hw.1
        exact ((he.symm.trans_le h).trans_eq hw.2.symm).not_gt hn
      · refine le_antisymm (hBelow (z ())) (le_of_not_gt fun hl ↦ ?_)
        obtain ⟨r, hr, hr1⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty 1 _) hl
        rcases Set.mem_insert_iff.mp hr with rfl | ⟨y, v, hv, rfl⟩
        · exact hr1.false
        · exact h ⟨pack y v, hPack (z ()) hv, hr1⟩
    · intro η hη hExists
      -- Compare with every competing norm, leaving half the available slack.
      let near : Set (Unit ⊕ κ → ℝ) := {z | (z ∈ level ∧
        ∀ w : κ → ℝ, Sum.elim (z ∘ Sum.inl) w ∈ level →
          z (Sum.inr cost) < w cost + z (Sum.inl ()) / 2) ∧ z (Sum.inr cost) < 1}
      have hNear : near.isSemialgebraic := Set.isSemialgebraicCostBelow
        (Set.isSemialgebraicNearFiber hLevel cost) cost 1
      have hFiber (t : ℝ) (ht : t ∈ Set.Ioo 0 η) :
          ∃ w : κ → ℝ, Sum.elim (fun _ : Unit ↦ t) w ∈ near := by
        obtain ⟨y, v, hv, hlt⟩ := hExists t ht
        have hlt1 := (hle t hv).trans_lt (hlt.trans_le (min_le_left _ _))
        obtain ⟨y', v', hv', hvnear⟩ := happrox t (t / 2) (half_pos ht.1) hlt1
        refine ⟨pack y' v', ⟨hPack t hv', fun w hw ↦ ?_⟩, (lt_min_iff.mp hvnear).1⟩
        have hcomp : lower t ≤ w cost := (hle t hw.1).trans_eq hw.2.symm
        exact (lt_min_iff.mp hvnear).2.trans_le (add_le_add_left hcomp _)
      obtain ⟨δ, hδ, curve, hcurve, hγ, hsign, hmono⟩ :=
        Set.existsRegularSection hNear Sum.inl hη hFiber
      refine ⟨δ, hδ.1, hδ.2, pos ∘ curve, vec ∘ curve, ?_, hγ, hsign, hmono⟩
      intro t ht
      obtain ⟨⟨⟨hc, hnorm⟩, hcompare⟩, hlt⟩ := hcurve t ht
      refine ⟨hc, lt_min (hnorm ▸ hlt) ?_⟩
      have hBound (r : ℝ) (hr : r ∈ norms t) : (curve t) cost - t / 2 ≤ r := by
        rcases Set.mem_insert_iff.mp hr with rfl | ⟨y, v, hv, rfl⟩
        · exact (sub_le_self _ (half_pos ht.1).le).trans hlt.le
        · exact sub_le_iff_le_add.mpr (hcompare (pack y v) (hPack t hv)).le
      have hl := le_csInf (Set.insert_nonempty 1 _) hBound
      have hnorm' : curve t cost = ‖vec (curve t)‖ := hnorm
      rw [Function.comp_apply, ← hnorm']
      linarith only [hl, ht.1]
  have hxU : x ∈ U := Metric.mem_ball_self zero_lt_one
  have hcandidate {t : ℝ} {y v} (hy : y ∈ U) (ht : (τ y).toReal - a = t)
      (hv : v ∈ Subdifferential.frechet τ y) : candidate t y v := by
    obtain ⟨hybot, hytop, _⟩ := Subdifferential.mem_frechet_iff.mp hv
    have hreal : a + t = (τ y).toReal := by linarith only [ht]
    exact ⟨hy, (EReal.coe_toReal hytop.ne hybot).symm.trans (congrArg ((↑) : ℝ → EReal) hreal.symm), hv⟩
  obtain ⟨hhigh, hselectRegular⟩ := hregular
  obtain ⟨η, hη, huniform | hsmall⟩ := Set.existsPositiveIntervalDecidingMembership hhigh
  · -- If every norm is at least one, the identity is already a desingularizer.
    refine ⟨fun s ↦ 1 * s, KurdykaLojasiewicz.atWithOfFrechetBound hbot htop hη
      Metric.isOpen_ball hxU (KurdykaLojasiewicz.IsDesingularizingOn.linear_coe zero_lt_one) ?_⟩
    intro y hy hs w hw
    have hnorm : lower ((τ y).toReal - a) = 1 := huniform _ hs
    rw [deriv_const_mul_id, one_mul, ← hnorm]
    exact hle _ (hcandidate hy rfl hw)
  · -- Outside the high levels, the clipped infimum is strictly below one.
    have hlow (t : ℝ) (ht : t ∈ Set.Ioo 0 η) : lower t < 1 :=
      lt_of_le_of_ne (csInf_le (hbdd t) (Set.mem_insert _ _)) (hsmall t ht)
    obtain ⟨δ, hδ, _, γ, v, hselect, hγ, hsign, hmono⟩ :=
      hselectRegular η hη fun t ht ↦ happrox t t ht.1 (hlow t ht)
    -- The fixed ball bounds each coordinate of the chosen curve.
    have hbddCoord (i : Fin d) : Bornology.IsBounded
        ((fun t ↦ γ t i) '' Set.Ioo 0 δ) := by
      let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) i
      have hball : Bornology.IsBounded U := Metric.isBounded_ball
      refine (p.lipschitzWith.isBounded_image hball).subset ?_
      rintro _ ⟨t, ht, rfl⟩
      exact Set.mem_image_of_mem p (hselect t ht).1.1
    obtain ⟨ψ, hψ, hmajor⟩ :=
      KurdykaLojasiewicz.existsDesingularizerMajorizingSpeed hδ hγ hbddCoord hsign hmono
    have hsub : Set.Ioo 0 (δ / 2) ⊆ Set.Ioo 0 δ := Set.Ioo_subset_Ioo_right (half_le_self hδ.le)
    refine KurdykaLojasiewicz.existsAtWithOfNearMinimalFrechetCurve hbot htop (half_pos hδ)
      Metric.isOpen_ball hxU ((hγ.differentiableOn one_ne_zero).mono hsub)
      (fun t ht ↦ (hselect t (hsub ht)).1.2.1) (fun t ht ↦ (hselect t (hsub ht)).1.2.2)
      ?_ hψ (fun t ht ↦ (hmajor t ht).1) (fun t ht ↦ (hmajor t ht).2)
    intro t ht y hy hgap w hw
    exact ((hselect t (hsub ht)).2.trans_le (min_le_right _ _)).le.trans
      (add_le_add_left (hle t (hcandidate hy hgap hw)) t)

namespace KurdykaLojasiewicz

/-- The derivative of an admissible desingularizer is
continuous on the strict level window. -/
lemma IsDesingularizingOn.continuousOn_deriv {η : ℝ} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn (η : EReal) φ) : ContinuousOn (deriv φ) (Set.Ioo 0 η) := by
  -- Identify the strict window before transferring the C¹ property to the real derivative.
  have hWindow : {s : ℝ | 0 < s ∧ (s : EReal) < η} = Set.Ioo 0 η := by
    ext s
    simp only [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, Set.mem_Ioo]
  have hSmooth := hφ.2.2.2.2.1
  rw [hWindow] at hSmooth
  with_unfolding_all
    exact ContDiffOn.continuousOn_deriv_of_isOpen hSmooth isOpen_Ioo le_rfl

/-- A uniform Fréchet norm bound on a closed ball gives
the fixed-desingularizer property on its interior. -/
lemma atWith_of_closedBall_frechet_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → EReal} {x : E} {R η : ℝ} {φ : ℝ → ℝ}
    (hbot : F x ≠ ⊥) (htop : F x < ⊤) (hR : 0 < R) (hη : 0 < η)
    (hφ : IsDesingularizingOn (η : EReal) φ)
    (hbound : ∀ y ∈ Metric.closedBall x R, ∀ v ∈ Subdifferential.frechet F y,
      (F y).toReal - (F x).toReal ∈ Set.Ioo 0 η →
      1 ≤ deriv φ ((F y).toReal - (F x).toReal) * ‖v‖) : AtWith F x φ := by
  exact atWithOfFrechetBound hbot htop hη Metric.isOpen_ball (Metric.mem_ball_self hR) hφ
    fun y hy hgap v hv ↦ hbound y (Metric.ball_subset_closedBall hy) v hv hgap

/-- A continuous increasing variation with antitone positive
derivative gives a concave desingularizer for a lower norm profile. -/
private lemma desingularizerOfAntitoneVariation {m A : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hzero : A 0 = 0) (hA : ContinuousOn A (Set.Ico 0 η))
    (hSmooth : ContDiffOn ℝ 1 A (Set.Ioo 0 η))
    (hAnti : AntitoneOn (deriv A) (Set.Ioo 0 η))
    (hm : ∀ t ∈ Set.Ioo 0 η, 0 ≤ m t)
    (hbound : ∀ t ∈ Set.Ioo 0 η, 1 ≤ (m t + t) * deriv A t) :
    ∃ δ ∈ Set.Ioc 0 η, ∃ φ, IsDesingularizingOn (δ : EReal) φ ∧
      ∀ t ∈ Set.Ioo 0 δ, 1 ≤ deriv φ t * m t := by
  have hdiff := hSmooth.differentiableOn one_ne_zero
  have hpos (t : ℝ) (ht : t ∈ Set.Ioo 0 η) : 0 < deriv A t :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (hbound t ht))
      (add_nonneg (hm t ht) ht.1.le)
  -- The slope from zero dominates the derivative at the right endpoint.
  have hSlope (t : ℝ) (ht : t ∈ Set.Ioo 0 η) : t * deriv A t ≤ A t := by
    have hcc : Set.Icc 0 t ⊆ Set.Ico 0 η := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
    have hoo : Set.Ioo 0 t ⊆ Set.Ioo 0 η := Set.Ioo_subset_Ioo_right ht.2.le
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope A ht.1 (hA.mono hcc) (hdiff.mono hoo)
    have hle := hAnti (hoo hc) ht hc.2.le
    rw [heq, hzero, sub_zero, sub_zero] at hle
    exact (le_div_iff₀' ht.1).mp hle
  have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), A t < 1 / 2 := by
    have hlim := hA 0 ⟨le_rfl, hη⟩
    rw [ContinuousWithinAt, hzero, nhdsWithin_Ico_eq_nhdsGE hη] at hlim
    exact (hlim.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).eventually
      (gt_mem_nhds (half_pos zero_lt_one))
  obtain ⟨ε, hε, hevent⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSmall
  let δ := min ε η
  have hSub : Set.Ioo 0 δ ⊆ Set.Ioo 0 η := Set.Ioo_subset_Ioo_right (min_le_right _ _)
  have hSub' : Set.Ico 0 δ ⊆ Set.Ico 0 η := Set.Ico_subset_Ico_right (min_le_right _ _)
  have hDeriv (t : ℝ) : deriv (fun u ↦ (2 : ℝ) * A u) t = 2 * deriv A t :=
    deriv_const_mul_field _
  refine ⟨δ, ⟨lt_min hε hη, min_le_right _ _⟩, fun t ↦ 2 * A t, ?_, ?_⟩
  · -- Rescaling the variation preserves regularity and concavity.
    have hConcave : ConcaveOn ℝ (Set.Ico 0 δ) A := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Ico _ _) (hA.mono hSub') ?_ ?_
      · rw [interior_Ico]
        exact hdiff.mono hSub
      · rw [interior_Ico]
        exact hAnti.mono hSub
    have hNonneg : ∀ t ∈ Set.Ico 0 δ, 0 ≤ 2 * A t := by
      intro t ht
      rcases ht.1.eq_or_lt with heq | hlt
      · simp only [← heq, hzero, mul_zero, le_refl]
      · exact mul_nonneg zero_le_two
          ((mul_nonneg hlt.le (hpos t (hSub ⟨hlt, ht.2⟩)).le).trans (hSlope t (hSub ⟨hlt, ht.2⟩)))
    have hScaled : ContDiffOn ℝ 1 (fun t ↦ 2 * A t) (Set.Ioo 0 δ) :=
      contDiffOn_const.mul (hSmooth.mono hSub)
    simp only [IsDesingularizingOn, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff]
    with_unfolding_all
      refine ⟨?_, hNonneg, continuousOn_const.mul (hA.mono hSub'),
        ConcaveOn.smul zero_le_two hConcave, hScaled, ?_⟩
    · rw [hzero, mul_zero]
    · intro t ht
      rw [hDeriv]
      exact mul_pos zero_lt_two (hpos t (hSub ht))
  · -- Near zero, the slack term uses at most half of the product lower bound.
    intro t ht
    have hSlack : t * deriv A t ≤ 1 / 2 :=
      (hSlope t (hSub ht)).trans (hevent ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).le
    have hProd := hbound t (hSub ht)
    rw [add_mul] at hProd
    rw [hDeriv]
    linarith only [hSlack, hProd]

/-- A variation with monotone or antitone derivative and
`1 ≤ (m t + t) * deriv A t` yields a desingularizer for `m`. -/
private lemma desingularizerOfVariationBound {m A : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hzero : A 0 = 0) (hA : ContinuousOn A (Set.Ico 0 η))
    (hSmooth : ContDiffOn ℝ 1 A (Set.Ioo 0 η))
    (hMono : MonotoneOn (deriv A) (Set.Ioo 0 η) ∨ AntitoneOn (deriv A) (Set.Ioo 0 η))
    (hm : ∀ t ∈ Set.Ioo 0 η, 0 ≤ m t)
    (hbound : ∀ t ∈ Set.Ioo 0 η, 1 ≤ (m t + t) * deriv A t) :
    ∃ δ ∈ Set.Ioc 0 η, ∃ φ, IsDesingularizingOn (δ : EReal) φ ∧
      ∀ t ∈ Set.Ioo 0 δ, 1 ≤ deriv φ t * m t := by
  rcases hMono with hIncreasing | hDecreasing
  · -- On a smaller interval an increasing derivative is bounded by an interior value.
    have hmid : η / 2 ∈ Set.Ioo 0 η := ⟨half_pos hη, half_lt_self hη⟩
    let L := deriv A (η / 2)
    have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le (hbound _ hmid))
      (add_nonneg (hm _ hmid) hmid.1.le)
    let δ := min (η / 2) (1 / (2 * L))
    refine ⟨δ, ⟨lt_min hmid.1 (one_div_pos.mpr (mul_pos zero_lt_two hL)),
      (min_le_left _ _).trans hmid.2.le⟩, fun t ↦ (2 * L) * t,
      IsDesingularizingOn.linear_coe (mul_pos zero_lt_two hL), ?_⟩
    intro t ht
    have htMid := ht.2.trans_le (min_le_left (η / 2) (1 / (2 * L)))
    have htη : t ∈ Set.Ioo 0 η := ⟨ht.1, htMid.trans hmid.2⟩
    have hStep := hIncreasing htη hmid htMid.le
    have hProd := (hbound t htη).trans
      (mul_le_mul_of_nonneg_left hStep (add_nonneg (hm t htη) ht.1.le))
    have hSlack := (le_div_iff₀ (mul_pos zero_lt_two hL)).mp
      (ht.2.le.trans (min_le_right (η / 2) (1 / (2 * L))))
    rw [add_mul] at hProd
    rw [deriv_const_mul_id]
    linarith only [hProd, hSlack]
  · exact desingularizerOfAntitoneVariation hη hzero hA hSmooth hDecreasing hm hbound

end KurdykaLojasiewicz

namespace Set

/-- The ball-constrained Fréchet relation at an affine
level, including the norm of the chosen vector, is semialgebraic. -/
lemma isSemialgebraicClosedBallLevelNorm {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2))
    (x : EuclideanSpace ℝ (Fin d)) (a R : ℝ) (hR : 0 ≤ R) :
    {z : Unit ⊕ (Fin d ⊕ (Fin d ⊕ Unit)) → ℝ |
      let y := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i)))
      let v := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inr (Sum.inl i))))
      y ∈ Metric.closedBall x R ∧ v ∈ Subdifferential.frechet (WithBot.some ∘ σ) y ∧
      σ y = ((a + z (Sum.inl ())) : WithTop ℝ) ∧ z (Sum.inr (Sum.inr (Sum.inr ()))) = ‖v‖
      }.isSemialgebraic := by
  classical
  let ι := Unit ⊕ (Fin d ⊕ (Fin d ⊕ Unit))
  let Y (i : Fin d) : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inr (Sum.inl i))
  let V (i : Fin d) : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl i)))
  let t : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inl ())
  let n : MvPolynomial ι ℝ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))
  have hBall := isSemialgebraicEval_le (∑ i, (Y i - MvPolynomial.C (x i)) ^ 2)
    (MvPolynomial.C (R ^ 2))
  have hNorm := isSemialgebraic_binary (isSemialgebraicEval_le 0 n)
    (isSemialgebraicEval_eq (n ^ 2) (∑ i, V i ^ 2)) And
  -- Combine polynomial constraints for the ball and the norm with the Fréchet relation.
  convert isSemialgebraic_binary hBall
    (isSemialgebraic_binary (isSemialgebraicFrechetAtValue hσ Y V (MvPolynomial.C a + t)) hNorm And)
    And using 1
  ext z
  simp only [mem_ofPred_eq, map_zero, map_sub, map_pow, map_add, map_sum,
    Y, V, t, n, MvPolynomial.eval_X, MvPolynomial.eval_C]
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i)))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inr (Sum.inl i))))
  have hSq (w : EuclideanSpace ℝ (Fin d)) := EuclideanSpace.real_norm_sq_eq w
  have hBallIff : y ∈ Metric.closedBall x R ↔ (∑ i, (y i - x i) ^ 2) ≤ R ^ 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg (y - x)) hR]
    rw [hSq (y - x)]
    simp only [PiLp.sub_apply]
  have hNormIff (s : ℝ) : s = ‖v‖ ↔ 0 ≤ s ∧ s ^ 2 = ∑ i, (v i) ^ 2 := by
    constructor
    · rintro rfl
      exact ⟨norm_nonneg _, hSq v⟩
    · rintro ⟨hs, hsq⟩
      exact (sq_eq_sq₀ hs (norm_nonneg _)).mp (hsq.trans (hSq v).symm)
  rw [hBallIff, hNormIff]
  constructor
  · rintro ⟨hball, hvector, hvalue, hnorm⟩
    refine ⟨hball, ⟨?_, hvector⟩, hnorm⟩
    rwa [WithTop.coe_add]
  · rintro ⟨hball, ⟨hvalue, hvector⟩, hnorm⟩
    exact ⟨hball, hvector, hvalue.trans (WithTop.coe_add _ _), hnorm⟩

end Set

/-- A positive tolerance yields a fiber element within
half that tolerance of the infimum, without requiring the infimum to be attained. -/
private lemma existsNearFiberInfimum {s : Set ℝ} (hs : s.Nonempty) (hb : BddBelow s)
    {t : ℝ} (ht : 0 < t) : ∃ n ∈ s, ∀ n' ∈ s, n < n' + t / 2 := by
  -- A witness strictly above the infimum is also within tolerance of every fiber value.
  obtain ⟨n, hn, hlt⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf s) (half_pos ht))
  exact ⟨n, hn, fun n' hn' ↦ hlt.trans_le (add_le_add_left (csInf_le hb hn') _)⟩

/-- A uniform half-tolerance comparison with all fiber
elements gives a strict full-tolerance bound relative to the infimum. -/
private lemma ltFiberInfimumAddOfNear {s : Set ℝ} (hs : s.Nonempty) {n t : ℝ} (ht : 0 < t)
    (hNear : ∀ n' ∈ s, n < n' + t / 2) : n < sInf s + t := by
  -- Subtract the tolerance before taking the greatest lower bound.
  have hlower : n - t / 2 ≤ sInf s := le_csInf hs fun n' hn' ↦ by
    linarith only [hNear n' hn']
  linarith only [hlower, ht]

/-- A proper, lower semicontinuous, semialgebraic objective has the
Kurdyka–Łojasiewicz property at every point of its effective domain. -/
theorem KurdykaLojasiewicz.atOfSemialgebraic {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hSemialgebraic : Function.isSemialgebraic (σ ∘ WithLp.toLp 2))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ withTopEffectiveDomain σ) :
    KurdykaLojasiewicz.At σ x := by
  have hfin := mem_withTopEffectiveDomain_iff.mp hx
  by_cases h : (Subdifferential.limitingOnDomain σ x).Nonempty
  · exact isKL_of_semialgebraic hSemialgebraic x h
  · rw [Subdifferential.limitingOnDomain_eq_limiting hfin] at h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    have hv : (WithBot.some ∘ σ) x = (a : EReal) := congrArg WithBot.some ha.symm
    exact existsAtWithOfNoncritical (hv ▸ EReal.coe_ne_bot a) (hv ▸ EReal.coe_lt_top a)
      (fun hz ↦ h ⟨0, hz⟩)
