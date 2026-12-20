/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.Curves
public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Power desingularizers from subgradient bounds

A local lower bound of the form `A * s ^ θ` on Fréchet subgradient norms
at positive value gap `s` passes to limiting subgradients. For
`0 < θ < 1`, it gives a Kurdyka–Łojasiewicz desingularizer proportional
to `s ^ (1 - θ)`.

A level-wise criterion obtains the lower bound from a differentiable
selection with bounded monotone coordinates and nearly minimal Fréchet
subgradient norms. A power upper bound on the gap divided by the
selected norm controls the slopes on the whole level.
-/

public section

open scoped BigOperators Topology

/-- The derivative of the scaled power `s ↦ c * s ^ q` at
a positive argument is `c * (q * s ^ (q - 1))`. -/
private lemma derivScaledPower {s : ℝ} (hs : 0 < s) (c q : ℝ) :
    deriv (fun t ↦ c * Real.rpow t q) s = c * (q * s ^ (q - 1)) := by
  -- Differentiate the power at a positive argument and multiply by the scale.
  have hd := Real.hasDerivAt_rpow_const (p := q) (Or.inl hs.ne')
  exact (hd.const_mul c).deriv

/-- Positive multiples of `s ↦ s ^ q` with `0 < q ≤ 1`
are admissible on finite nonnegative level windows. -/
theorem KurdykaLojasiewicz.isDesingularizingOn_scaled_rpow {c q ε : ℝ} (hc : 0 < c)
    (hq : 0 < q) (hq' : q ≤ 1) :
    KurdykaLojasiewicz.IsDesingularizingOn ε (fun s ↦ c * Real.rpow s q) := by
  -- On the closed-at-zero window the power is continuous and concave.
  have hWindow : {s : ℝ | 0 ≤ s ∧ (s : EReal) < (ε : EReal)} = Set.Ico 0 ε := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, EReal.coe_lt_coe_iff]
  have hSub : Set.Ico 0 ε ⊆ Set.Ici (0 : ℝ) := fun _ h ↦ h.1
  have hConcave : ConcaveOn ℝ (Set.Ico 0 ε) (fun s ↦ c * Real.rpow s q) :=
    ((Real.concaveOn_rpow hq.le hq').subset hSub (convex_Ico 0 ε)).smul hc.le
  have hZero : c * Real.rpow 0 q = 0 := by
    rw [Real.rpow_eq_pow, Real.zero_rpow hq.ne', mul_zero]
  refine ⟨hZero, fun s hs ↦ mul_nonneg hc.le (Real.rpow_nonneg hs.1 q),
    ((Real.continuous_rpow_const hq.le).const_mul c).continuousOn, hWindow.symm ▸ hConcave, ?_, ?_⟩
  -- Positivity of the argument gives smoothness and a positive derivative.
  · intro s hs
    exact ((Real.contDiffAt_rpow_const_of_ne hs.1.ne').const_smul c).contDiffWithinAt
  · intro s hs
    rw [derivScaledPower hs.1]
    exact mul_pos hc (mul_pos hq (Real.rpow_pos_of_pos hs.1 _))

/-- A power lower bound for Fréchet subgradient norms on a
strict level window also holds for limiting subgradients there. -/
private lemma limitingNorm_ge_power {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : E → EReal} {U : Set E} (hU : IsOpen U) {a ε A θ : ℝ}
    (hF : ∀ y ∈ U, ∀ v ∈ Subdifferential.frechet σ y,
      0 < (σ y).toReal - a → (σ y).toReal - a < ε → A * ((σ y).toReal - a) ^ θ ≤ ‖v‖)
    {y v : E} (hy : y ∈ U) (hBot : σ y ≠ ⊥) (hTop : σ y < ⊤)
    (hs : 0 < (σ y).toReal - a) (hsε : (σ y).toReal - a < ε)
    (hv : v ∈ Subdifferential.limiting σ y) : A * ((σ y).toReal - a) ^ θ ≤ ‖v‖ := by
  -- Along the defining sequence, function values and their finite real gaps converge.
  obtain ⟨points, grads, hFrechet, hPoints, hValues, hGrads⟩ :=
    Subdifferential.mem_limiting_iff.mp hv
  have hGap : Filter.Tendsto (fun k ↦ (σ (points k)).toReal - a) Filter.atTop
      (𝓝 ((σ y).toReal - a)) :=
    ((EReal.tendsto_toReal hTop.ne hBot).comp hValues).sub_const a
  have hPower := (Real.continuousAt_rpow_const _ θ (.inl hs.ne')).const_mul A
  refine le_of_tendsto_of_tendsto (hPower.tendsto.comp hGap) hGrads.norm ?_
  -- Both the spatial neighborhood and the strict gap constraints are open.
  have hIn := hPoints.eventually (hU.mem_nhds hy)
  have hGapIn := hGap.eventually (Ioo_mem_nhds hs hsε)
  filter_upwards [hIn, hGapIn] with k hk hkGap
  exact hF (points k) hk (grads k) (hFrechet k) hkGap.1 hkGap.2

/-- A positive power lower bound for local Fréchet subgradient
norms gives a power KL desingularizer at a finite base point. -/
lemma KurdykaLojasiewicz.atWith_of_frechet_power_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → WithTop ℝ} {z₀ : E}
    (hz₀ : (Subdifferential.limitingOnDomain F z₀).Nonempty)
    (hBound : let σ : E → EReal := WithBot.some ∘ F
      ∃ (U : Set E) (ε A θ : ℝ), IsOpen U ∧ z₀ ∈ U ∧ 0 < ε ∧ 0 < A ∧ 0 < θ ∧ θ < 1 ∧
        ∀ y ∈ U, ∀ v ∈ Subdifferential.frechet σ y,
          0 < (σ y).toReal - (σ z₀).toReal → (σ y).toReal - (σ z₀).toReal < ε →
          A * ((σ y).toReal - (σ z₀).toReal) ^ θ ≤ ‖v‖) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      KurdykaLojasiewicz.AtWith (WithBot.some ∘ F) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  -- The domain guard gives a finite base value, and the power bound supplies the window.
  obtain ⟨v₀, hv₀⟩ := hz₀
  obtain ⟨U, ε, A, θ, hU, hIn, hε, hA, hθ, hθ', hF⟩ := hBound
  let σ : E → EReal := WithBot.some ∘ F
  have hBaseBot : σ z₀ ≠ ⊥ := WithBot.coe_ne_bot
  have hBaseTop : σ z₀ < ⊤ :=
    WithBot.coe_lt_coe.mpr (Subdifferential.mem_limitingOnDomain_iff.mp hv₀).1
  let c := (A * (1 - θ))⁻¹
  have hq : 0 < 1 - θ := sub_pos.mpr hθ'
  have hc : 0 < c := inv_pos.mpr (mul_pos hA hq)
  refine ⟨c, θ, hc, hθ, hθ'.le, hBaseBot, hBaseTop, ε, U, EReal.coe_pos.mpr hε, hU.mem_nhds hIn,
    KurdykaLojasiewicz.isDesingularizingOn_scaled_rpow hc hq (sub_le_self _ hθ.le), ?_⟩
  intro y hy hBot hTop s hs hsε
  -- The bound on every limiting subgradient bounds the extended distance, even if the set is empty.
  have hDist : ENNReal.ofReal (A * s ^ θ) ≤ Metric.infEDist 0 (Subdifferential.limiting σ y) := by
    refine Metric.le_infEDist.mpr (fun v hv ↦ ?_)
    rw [edist_dist, dist_zero_left]
    exact ENNReal.ofReal_le_ofReal (limitingNorm_ge_power hU hF hy hBot hTop hs
      (EReal.coe_lt_coe_iff.mp hsε) hv)
  -- The derivative and the power bound multiply to one by the choice of scale.
  have hDeriv := derivScaledPower hs c (1 - θ)
  have hDP : 0 ≤ c * ((1 - θ) * s ^ (1 - θ - 1)) :=
    (mul_pos hc (mul_pos hq (Real.rpow_pos_of_pos hs _))).le
  have hProd : (c * ((1 - θ) * s ^ (1 - θ - 1))) * (A * s ^ θ) = 1 := by
    have hExp : 1 - θ - 1 + θ = 0 := by ring
    calc
      _ = (A * (1 - θ))⁻¹ * (A * (1 - θ)) * (s ^ (1 - θ - 1) * s ^ θ) := by
        dsimp only [c]
        ring
      _ = 1 := by
        rw [inv_mul_cancel₀ (mul_pos hA hq).ne', ← Real.rpow_add hs, hExp, Real.rpow_zero, mul_one]
  rw [hDeriv]
  calc
    1 = ENNReal.ofReal (c * ((1 - θ) * s ^ (1 - θ - 1))) * ENNReal.ofReal (A * s ^ θ) := by
      rw [← ENNReal.ofReal_mul hDP, hProd, ENNReal.ofReal_one]
    _ ≤ _ := by gcongr

/-- A nonnegative function with a power upper bound and a
monotone or antitone derivative has a derivative upper bound on a smaller interval. -/
private lemma Real.deriv_le_rpow_of_monotoneDeriv {V : ℝ → ℝ} {b C q t : ℝ} (hC : 0 ≤ C)
    (hDiff : DifferentiableOn ℝ V (Set.Ioo 0 b))
    (hV : ∀ x ∈ Set.Ioo 0 b, 0 ≤ V x ∧ V x ≤ C * x ^ q)
    (hMono : MonotoneOn (deriv V) (Set.Ioo 0 b) ∨ AntitoneOn (deriv V) (Set.Ioo 0 b))
    (ht : 0 < t) (htb : t < b / 2) : deriv V t ≤ C * (2 + (2 : ℝ) ^ q) * t ^ (q - 1) := by
  have htIn : t ∈ Set.Ioo 0 b := ⟨ht, by linarith⟩
  have hSecant {x y : ℝ} (hx : 0 < x) (hy : y < b) (hxy : x < y) :
      ∃ c ∈ Set.Ioo x y, deriv V c = (V y - V x) / (y - x) := by
    have hSub : Set.Icc x y ⊆ Set.Ioo 0 b := fun _ hz ↦ ⟨hx.trans_le hz.1, hz.2.trans_lt hy⟩
    exact exists_deriv_eq_slope V hxy (hDiff.continuousOn.mono hSub)
      (hDiff.mono (Set.Ioo_subset_Icc_self.trans hSub))
  have hPower : t ^ (q - 1) = t ^ q / t := by rw [Real.rpow_sub ht, Real.rpow_one]
  have hCoeff : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg zero_le_two _
  rcases hMono with hInc | hDec
  · -- An increasing derivative is bounded by the forward dyadic secant.
    have hTwo : t < 2 * t := by linarith
    have hEnd : 2 * t ∈ Set.Ioo 0 b := ⟨ht.trans hTwo, by linarith⟩
    obtain ⟨c, hc, hEq⟩ := hSecant ht hEnd.2 hTwo
    have hcIn : c ∈ Set.Ioo 0 b := ⟨ht.trans hc.1, hc.2.trans hEnd.2⟩
    have hDen : 2 * t - t = t := by ring
    calc
      deriv V t ≤ deriv V c := hInc htIn hcIn hc.1.le
      _ = (V (2 * t) - V t) / t := by rw [hEq, hDen]
      _ ≤ C * (2 * t) ^ q / t :=
        div_le_div_of_nonneg_right ((sub_le_self _ (hV t htIn).1).trans (hV _ hEnd).2) ht.le
      _ ≤ C * (2 + (2 : ℝ) ^ q) * t ^ (q - 1) := by
        rw [Real.mul_rpow zero_le_two ht.le, hPower, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ ht.le
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_two) hC)
          (Real.rpow_nonneg ht.le _)
  · -- A decreasing derivative is bounded by the backward dyadic secant.
    have hHalf : t / 2 ∈ Set.Ioo 0 b := ⟨half_pos ht, (half_lt_self ht).trans htIn.2⟩
    obtain ⟨c, hc, hEq⟩ := hSecant hHalf.1 htIn.2 (half_lt_self ht)
    have hcIn : c ∈ Set.Ioo 0 b := ⟨hHalf.1.trans hc.1, hc.2.trans htIn.2⟩
    have hDen : t - t / 2 = t / 2 := by ring
    calc
      deriv V t ≤ deriv V c := hDec hcIn htIn hc.2.le
      _ = (V t - V (t / 2)) / (t / 2) := by rw [hEq, hDen]
      _ ≤ C * t ^ q / (t / 2) :=
        div_le_div_of_nonneg_right ((sub_le_self _ (hV _ hHalf).1).trans (hV t htIn).2) hHalf.1.le
      _ = C * 2 * t ^ (q - 1) := by
        rw [hPower]
        ring
      _ ≤ C * (2 + (2 : ℝ) ^ q) * t ^ (q - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hCoeff) hC)
          (Real.rpow_nonneg ht.le _)

open scoped RealInnerProductSpace in
/-- A differentiable selection at affine levels with a power
speed bound and additive near-minimality gives a uniform power lower bound on the slopes. -/
private lemma Subdifferential.existsPowerBound_of_levelSelection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → EReal} {U : Set E} {a ε B q : ℝ} {γ v : ℝ → E}
    (hε : 0 < ε) (hB : 0 < B) (hq : 0 < q)
    (hLevel : ∀ t ∈ Set.Ioo 0 ε, σ (γ t) = ((a + t : ℝ) : EReal))
    (hFrechet : ∀ t ∈ Set.Ioo 0 ε, v t ∈ frechet σ (γ t))
    (hDiff : ∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ γ t)
    (hSpeed : ∀ t ∈ Set.Ioo 0 ε, ‖deriv γ t‖ ≤ B * t ^ (q - 1))
    (hMinimal : ∀ t ∈ Set.Ioo 0 ε, ∀ y ∈ U, ∀ w ∈ frechet σ y,
      σ y = ((a + t : ℝ) : EReal) → ‖v t‖ ≤ ‖w‖ + t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ∀ y ∈ U, ∀ w ∈ frechet σ y,
      σ y = ((a + t : ℝ) : EReal) → (2 * B)⁻¹ * t ^ (1 - q) ≤ ‖w‖ := by
  -- Shrink the window so that the additive selection slack is at most half the bound.
  have hA : 0 < (2 * B)⁻¹ := inv_pos.mpr (mul_pos two_pos hB)
  have hCont := (Real.continuous_rpow_const hq.le).continuousAt (x := 0)
  have hAtZero : (0 : ℝ) ^ q < (2 * B)⁻¹ := by rwa [Real.zero_rpow hq.ne']
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, t ^ q < (2 * B)⁻¹ := hCont.eventually (gt_mem_nhds hAtZero)
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp hSmall
  refine ⟨min r ε, lt_min hr hε, fun t ht y hy w hw hVal ↦ ?_⟩
  have htIn : t ∈ Set.Ioo 0 ε := ⟨ht.1, ht.2.trans_le (min_le_right ..)⟩
  have htDist : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left ..)
  have hPowLt := hBall htDist
  have hPowPos := Real.rpow_pos_of_pos ht.1 (1 - q)
  have hSumPow : t ^ q * t ^ (1 - q) = t := by
    rw [← Real.rpow_add ht.1, add_sub_cancel, Real.rpow_one]
  have hCancelPow : t ^ (q - 1) * t ^ (1 - q) = 1 := by
    rw [← Real.rpow_add ht.1, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  -- The chain identity bounds the selected slope from below by the reciprocal speed.
  have hDeriv : HasDerivAt (fun s : ℝ ↦ a + s) 1 t := (hasDerivAt_id t).const_add a
  have hLevelNear : ∀ᶠ s in 𝓝 t, σ (γ s) = ((a + s : ℝ) : EReal) :=
    Filter.Eventually.mono (Ioo_mem_nhds htIn.1 htIn.2) (fun s hs ↦ hLevel s hs)
  have hChain := Subdifferential.inner_deriv_eq_of_mem_frechet (hDiff t htIn).hasDerivAt hDeriv hLevelNear
    (hFrechet t htIn)
  have hProd : 1 ≤ ‖v t‖ * (B * t ^ (q - 1)) := calc
    1 = ⟪v t, deriv γ t⟫ := hChain.symm
    _ ≤ ‖v t‖ * ‖deriv γ t‖ := real_inner_le_norm _ _
    _ ≤ ‖v t‖ * (B * t ^ (q - 1)) := mul_le_mul_of_nonneg_left (hSpeed t htIn) (norm_nonneg _)
  have hLower : B⁻¹ * t ^ (1 - q) ≤ ‖v t‖ := by
    apply (mul_le_mul_iff_left₀ hB).mp
    have hProd' := mul_le_mul_of_nonneg_right hProd hPowPos.le
    rw [one_mul, mul_assoc, mul_assoc, hCancelPow, mul_one] at hProd'
    calc
      (B⁻¹ * t ^ (1 - q)) * B = t ^ (1 - q) := by
        rw [mul_right_comm, inv_mul_cancel₀ hB.ne', one_mul]
      _ ≤ ‖v t‖ * B := hProd'
  have hSlack : t ≤ (2 * B)⁻¹ * t ^ (1 - q) := calc
    t = t ^ q * t ^ (1 - q) := hSumPow.symm
    _ ≤ (2 * B)⁻¹ * t ^ (1 - q) := mul_le_mul_of_nonneg_right hPowLt.le hPowPos.le
  have hTwice : 2 * ((2 * B)⁻¹ * t ^ (1 - q)) = B⁻¹ * t ^ (1 - q) := by
    rw [mul_inv_rev]
    ring
  linarith [hMinimal t htIn y hy w hw hVal]

/-- A nonempty level fiber admits Fréchet subgradients with
norm arbitrarily close to the infimum over that fiber. -/
lemma Subdifferential.exists_near_minimal_frechet_at_level {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → EReal} {U : Set E} {r : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hFiber : ∃ y ∈ U, σ y = (r : EReal) ∧ (frechet σ y).Nonempty) :
    ∃ y ∈ U, ∃ v ∈ frechet σ y, σ y = (r : EReal) ∧
      ∀ x ∈ U, ∀ w ∈ frechet σ x, σ x = (r : EReal) → ‖v‖ ≤ ‖w‖ + δ := by
  -- The set of candidate norms is bounded below by zero; attainment is not required.
  let S : Set ℝ := {s | ∃ y ∈ U, ∃ v ∈ frechet σ y, σ y = (r : EReal) ∧ s = ‖v‖}
  obtain ⟨y, hy, hr, v, hv⟩ := hFiber
  have hNonempty : S.Nonempty := ⟨‖v‖, y, hy, v, hv, hr, rfl⟩
  have hBelow : BddBelow S := ⟨0, fun _ ⟨_, _, w, _, _, he⟩ ↦ he.symm ▸ norm_nonneg w⟩
  obtain ⟨s, ⟨x, hx, u, hu, hVal, hs⟩, hsBound⟩ := Real.lt_sInf_add_pos hNonempty hδ
  refine ⟨x, hx, u, hu, hVal, fun z hz w hw hzw ↦ ?_⟩
  have hwS : ‖w‖ ∈ S := ⟨z, hz, w, hw, hzw, rfl⟩
  exact ((hs.symm ▸ hsBound : ‖u‖ < sInf S + δ).trans_le
    (add_le_add_left (csInf_le hBelow hwS) δ)).le

/-- Near a given level, either absence of slopes or a
near-minimal level curve controlled by a monotone power-bounded variation gives a power bound. -/
private lemma Subdifferential.existsPowerBound_of_levelBehavior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : E → EReal} {U : Set E} {a : ℝ}
    (hWindow : ∃ ε > (0 : ℝ),
      (∀ t ∈ Set.Ioo 0 ε, ¬ ∃ y ∈ U, σ y = ((a + t : ℝ) : EReal) ∧ (frechet σ y).Nonempty) ∨
      ∃ (γ v : ℝ → E) (V : ℝ → ℝ) (C q : ℝ), 0 < C ∧ 0 < q ∧ q < 1 ∧
        DifferentiableOn ℝ V (Set.Ioo 0 ε) ∧
        (MonotoneOn (deriv V) (Set.Ioo 0 ε) ∨ AntitoneOn (deriv V) (Set.Ioo 0 ε)) ∧
        (∀ t ∈ Set.Ioo 0 ε, 0 ≤ V t ∧ V t ≤ C * t ^ q) ∧
        (∀ t ∈ Set.Ioo 0 ε, σ (γ t) = ((a + t : ℝ) : EReal)) ∧
        (∀ t ∈ Set.Ioo 0 ε, v t ∈ frechet σ (γ t)) ∧
        (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ γ t) ∧
        (∀ t ∈ Set.Ioo 0 ε, ‖deriv γ t‖ ≤ deriv V t) ∧
        ∀ t ∈ Set.Ioo 0 ε, ∀ y ∈ U, ∀ w ∈ frechet σ y,
          σ y = ((a + t : ℝ) : EReal) → ‖v t‖ ≤ ‖w‖ + t) :
    ∃ δ A θ : ℝ, 0 < δ ∧ 0 < A ∧ 0 < θ ∧ θ < 1 ∧
      ∀ t ∈ Set.Ioo 0 δ, ∀ y ∈ U, ∀ w ∈ frechet σ y,
        σ y = ((a + t : ℝ) : EReal) → A * t ^ θ ≤ ‖w‖ := by
  obtain ⟨ε, hε, hEmpty | hCurve⟩ := hWindow
  · -- When the positive level fibers are empty, the slope inequalities are vacuous.
    have hθ₀ : 0 < (1 / 2 : ℝ) := half_pos one_pos
    have hθ₁ : (1 / 2 : ℝ) < 1 := half_lt_self one_pos
    refine ⟨ε, 1, 1 / 2, hε, one_pos, hθ₀, hθ₁, fun t ht y hy w hw hVal ↦ ?_⟩
    exact (hEmpty t ht ⟨y, hy, hVal, w, hw⟩).elim
  · -- Otherwise the dyadic estimate bounds the speed, and the comparison removes the slack.
    obtain ⟨γ, v, V, C, q, hC, hq, hq', hDiff, hMono, hPower, hLevel, hFrechet, hγ, hV, hMin⟩ :=
      hCurve
    let B := C * (2 + (2 : ℝ) ^ q)
    have hB : 0 < B :=
      mul_pos hC (add_pos_of_pos_of_nonneg two_pos (Real.rpow_nonneg zero_le_two _))
    have hSub : Set.Ioo 0 (ε / 2) ⊆ Set.Ioo 0 ε :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans (half_lt_self hε)⟩
    have hSpeed (t : ℝ) (ht : t ∈ Set.Ioo 0 (ε / 2)) : ‖deriv γ t‖ ≤ B * t ^ (q - 1) :=
      (hV t (hSub ht)).trans
        (Real.deriv_le_rpow_of_monotoneDeriv hC.le hDiff hPower hMono ht.1 ht.2)
    obtain ⟨δ, hδ, hPower⟩ := existsPowerBound_of_levelSelection (half_pos hε) hB hq
      (fun t ht ↦ hLevel t (hSub ht)) (fun t ht ↦ hFrechet t (hSub ht))
      (fun t ht ↦ hγ t (hSub ht)) hSpeed (fun t ht ↦ hMin t (hSub ht))
    exact ⟨δ, (2 * B)⁻¹, 1 - q, hδ, inv_pos.mpr (mul_pos two_pos hB), sub_pos.mpr hq',
      sub_lt_self 1 hq, hPower⟩

/-- An increasing scalar variation whose derivative dominates
the reciprocal of a positive monotone profile controls the profile by dyadic secants. -/
private lemma Real.tendsto_div_of_monotoneProfile {V g : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hDiff : DifferentiableOn ℝ V (Set.Ioo 0 ε))
    (hV : MonotoneOn V (Set.Ioo 0 ε)) (hBelow : BddBelow (V '' Set.Ioo 0 ε))
    (hg : ∀ t ∈ Set.Ioo 0 ε, 0 < g t)
    (hMono : MonotoneOn g (Set.Ioo 0 ε) ∨ AntitoneOn g (Set.Ioo 0 ε))
    (hDeriv : ∀ t ∈ Set.Ioo 0 ε, 1 ≤ g t * deriv V t) :
    Filter.Tendsto (fun t ↦ t / g t) (𝓝[>] 0) (𝓝 0) := by
  -- A mean-value point in either dyadic interval compares with the profile at `t`.
  have hSecant {x y t : ℝ} (hx : x ∈ Set.Ioo 0 ε) (hy : y ∈ Set.Ioo 0 ε) (hxy : x < y)
      (ht : t ∈ Set.Ioo 0 ε) (hCompare : ∀ c ∈ Set.Ioo x y, g c ≤ g t) :
      (y - x) / g t ≤ V y - V x := by
    have hSub : Set.Icc x y ⊆ Set.Ioo 0 ε :=
      fun _ hz ↦ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope V hxy (hDiff.continuousOn.mono hSub)
      (hDiff.mono (Set.Ioo_subset_Icc_self.trans hSub))
    have hcIn := hSub (Set.Ioo_subset_Icc_self hc)
    have hcPos : 0 < deriv V c := pos_of_mul_pos_right (zero_lt_one.trans_le (hDeriv c hcIn))
      (hg c hcIn).le
    have hInv : 1 / g t ≤ (V y - V x) / (y - x) := by
      rw [← hEq, div_le_iff₀ (hg t ht), mul_comm]
      exact (hDeriv c hcIn).trans (mul_le_mul_of_nonneg_right (hCompare c hc) hcPos.le)
    have hMul := (le_div_iff₀ (sub_pos.mpr hxy)).mp hInv
    simpa only [div_mul_eq_mul_div, one_mul] using hMul
  have hBounds : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t / g t ∧
      t / g t ≤ 2 * (V (2 * t) - V ((1 / 2) * t)) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with t ht
    have htIn : t ∈ Set.Ioo 0 ε := ⟨ht.1, ht.2.trans (half_lt_self hε)⟩
    have hHalf : (1 / 2 : ℝ) * t < t := by linarith [ht.1]
    have hTwo : t < 2 * t := by linarith [ht.1]
    have hDouble : 2 * t < ε := by linarith [ht.2]
    have hLower : (1 / 2 : ℝ) * t ∈ Set.Ioo 0 ε :=
      ⟨mul_pos (half_pos one_pos) ht.1, hHalf.trans htIn.2⟩
    have hUpper : 2 * t ∈ Set.Ioo 0 ε := ⟨ht.1.trans hTwo, hDouble⟩
    refine ⟨div_nonneg ht.1.le (hg t htIn).le, ?_⟩
    rcases hMono with hInc | hDec
    · have hBack := hSecant hLower htIn hHalf htIn
        (fun c hc ↦ hInc ⟨hLower.1.trans hc.1, hc.2.trans htIn.2⟩ htIn hc.2.le)
      have hDen : t - (1 / 2 : ℝ) * t = t / 2 := by ring
      rw [hDen, div_right_comm] at hBack
      linarith [hV htIn hUpper hTwo.le]
    · have hForward := hSecant htIn hUpper hTwo htIn
        (fun c hc ↦ hDec htIn ⟨ht.1.trans hc.1, hc.2.trans hUpper.2⟩ hc.1.le)
      have hDen : 2 * t - t = t := by ring
      rw [hDen] at hForward
      have hL := hV hLower htIn hHalf.le
      have hR := hV htIn hUpper hTwo.le
      linarith
  -- Both scaled arguments approach the same finite right limit of the variation.
  have hLim := hV.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr hε) hBelow
  have hScale (k : ℝ) (hk : 0 < k) :
      Filter.Tendsto (fun t ↦ V (k * t)) (𝓝[>] 0) (𝓝 (sInf (V '' Set.Ioo 0 ε))) :=
    fun _ hs ↦ eventually_nhdsGT_zero_mul_left hk (hLim hs)
  have hUpperLim := ((hScale 2 two_pos).sub (hScale (1 / 2) (half_pos one_pos))).const_mul 2
  have hZero : Filter.Tendsto (fun t ↦ 2 * (V (2 * t) - V ((1 / 2) * t))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, mul_zero] using hUpperLim
  exact squeeze_zero' (hBounds.mono fun _ ht ↦ ht.1) (hBounds.mono fun _ ht ↦ ht.2) hZero

/-- The Euclidean norm is bounded by the sum of the absolute
values of the coordinates. -/
private lemma euclideanNorm_le_sumAbs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i, |x i| := by
  -- Each squared coordinate is bounded by its absolute value times the full sum.
  have hNonneg : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg x) hNonneg, EuclideanSpace.real_norm_sq_eq, pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  calc
    x i ^ 2 = |x i| * |x i| := by rw [← pow_two, sq_abs]
    _ ≤ |x i| * (∑ j, |x j|) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)

/-- A differentiable curve with bounded monotone coordinates
admits a bounded-below increasing scalar variation whose derivative dominates its speed. -/
private lemma existsCoordinateVariation {ι : Type*} [Fintype ι] {γ : ℝ → EuclideanSpace ℝ ι}
    {ε M : ℝ} (hDiff : ∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ γ t)
    (hBound : ∀ t ∈ Set.Ioo 0 ε, ∀ i, |γ t i| ≤ M)
    (hCoord : ∀ i, MonotoneOn (fun t ↦ γ t i) (Set.Ioo 0 ε) ∨
      AntitoneOn (fun t ↦ γ t i) (Set.Ioo 0 ε)) :
    ∃ V : ℝ → ℝ, DifferentiableOn ℝ V (Set.Ioo 0 ε) ∧ MonotoneOn V (Set.Ioo 0 ε) ∧
      BddBelow (V '' Set.Ioo 0 ε) ∧ ∀ t ∈ Set.Ioo 0 ε, ‖deriv γ t‖ ≤ deriv V t := by
  classical
  -- Reverse each decreasing coordinate so its contribution to the variation increases.
  let k : ι → ℝ := fun i ↦ if MonotoneOn (fun t ↦ γ t i) (Set.Ioo 0 ε) then 1 else -1
  let V : ℝ → ℝ := fun t ↦ ∑ i, k i * γ t i
  have hMono (i : ι) : MonotoneOn (fun t ↦ k i * γ t i) (Set.Ioo 0 ε) := by
    by_cases hi : MonotoneOn (fun t ↦ γ t i) (Set.Ioo 0 ε)
    · simpa only [k, ite_eq_left hi, one_mul] using hi
    · simpa only [k, ite_eq_right hi, neg_one_mul] using ((hCoord i).resolve_left hi).neg
  have hDeriv (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) (i : ι) :
      HasDerivAt (fun r ↦ k i * γ r i) (k i * deriv γ t i) t :=
    ((PiLp.proj 2 (fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hDiff t ht).hasDerivAt).const_mul (k i)
  have hSum (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) :
      HasDerivAt V (∑ i, k i * deriv γ t i) t :=
    HasDerivAt.fun_sum (fun i _ ↦ hDeriv t ht i)
  refine ⟨V, fun t ht ↦ (hSum t ht).differentiableAt.differentiableWithinAt,
    fun x hx y hy hxy ↦ Finset.sum_le_sum fun i _ ↦ hMono i hx hy hxy, ?_, ?_⟩
  · refine ⟨∑ _i : ι, -M, ?_⟩
    intro x hx
    obtain ⟨t, ht, he⟩ := hx
    rw [← he]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := abs_le.mp (hBound t ht i)
    by_cases h : MonotoneOn (fun t ↦ γ t i) (Set.Ioo 0 ε)
    · simpa only [k, ite_eq_left h, one_mul] using hi.1
    · simpa only [k, ite_eq_right h, neg_one_mul, neg_le_neg_iff] using hi.2
  · -- At interior points the signed coordinate derivative equals its absolute value.
    intro t ht
    rw [(hSum t ht).deriv]
    refine (euclideanNorm_le_sumAbs (deriv γ t)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hAcc : AccPt t (Filter.principal (Set.Ioo 0 ε)) := by
      apply accPt_principal_iff_nhdsWithin.mpr
      rw [Set.sdiff_eq,
        nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht))]
      infer_instance
    have hSign : 0 ≤ k i * deriv γ t i :=
      (hDeriv t ht i).hasDerivWithinAt.nonneg_of_monotoneOn hAcc (hMono i)
    have hi : |k i| = 1 := by
      by_cases h : MonotoneOn (fun r ↦ γ r i) (Set.Ioo 0 ε)
      · simp only [k, ite_eq_left h, abs_one]
      · simp only [k, ite_eq_right h, abs_neg, abs_one]
    rw [← abs_of_nonneg hSign, abs_mul, hi, one_mul]

open scoped RealInnerProductSpace in
/-- On a bounded monotone-coordinate level curve, the gap
divided by the norm of a monotone Fréchet slope profile tends to zero from the right. -/
private lemma Subdifferential.tendsto_levelGap_div_norm {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (chart : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {σ : E → EReal} {γ v : ℝ → E} {a ε M : ℝ}
    (hε : 0 < ε) (hLevel : ∀ t ∈ Set.Ioo 0 ε, σ (γ t) = ((a + t : ℝ) : EReal))
    (hFrechet : ∀ t ∈ Set.Ioo 0 ε, v t ∈ frechet σ (γ t))
    (hDiff : ∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ γ t)
    (hBound : ∀ t ∈ Set.Ioo 0 ε, ∀ i, |chart (γ t) i| ≤ M)
    (hCoord : ∀ i, MonotoneOn (fun t ↦ chart (γ t) i) (Set.Ioo 0 ε) ∨
      AntitoneOn (fun t ↦ chart (γ t) i) (Set.Ioo 0 ε))
    (hMono : MonotoneOn (fun t ↦ ‖v t‖) (Set.Ioo 0 ε) ∨
      AntitoneOn (fun t ↦ ‖v t‖) (Set.Ioo 0 ε)) :
    (∀ t ∈ Set.Ioo 0 ε, 0 < ‖v t‖) ∧
      Filter.Tendsto (fun t ↦ t / ‖v t‖) (𝓝[>] 0) (𝓝 0) := by
  -- The derivative of the affine value is one, so every selected slope is nonzero.
  have hSpeed (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) : 1 ≤ ‖v t‖ * ‖deriv γ t‖ := by
    have hVal : ∀ᶠ r in 𝓝 t, σ (γ r) = ((a + r : ℝ) : EReal) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) hLevel
    have hInner := Subdifferential.inner_deriv_eq_of_mem_frechet (hDiff t ht).hasDerivAt
      ((hasDerivAt_id t).const_add a) hVal (hFrechet t ht)
    simpa only [hInner] using real_inner_le_norm (v t) (deriv γ t)
  have hPos (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) : 0 < ‖v t‖ :=
    pos_of_mul_pos_left (zero_lt_one.trans_le (hSpeed t ht)) (norm_nonneg _)
  -- The variation majorizes speed, allowing either dyadic secant comparison.
  have hMapped (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) :
      HasDerivAt (fun r ↦ chart (γ r)) (chart (deriv γ t)) t :=
    chart.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hDiff t ht).hasDerivAt
  obtain ⟨V, hVDiff, hVMono, hVBelow, hVSpeed⟩ := existsCoordinateVariation
    (fun t ht ↦ (hMapped t ht).differentiableAt) hBound hCoord
  have hMajor (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) : ‖deriv γ t‖ ≤ deriv V t := by
    simpa only [(hMapped t ht).deriv, chart.norm_map] using hVSpeed t ht
  exact ⟨hPos, Real.tendsto_div_of_monotoneProfile hε hVDiff hVMono hVBelow hPos hMono
    (fun t ht ↦ (hSpeed t ht).trans (mul_le_mul_of_nonneg_left (hMajor t ht) (norm_nonneg _)))⟩

/-- A positive germ tending to zero with a nonzero monomial
asymptotic is bounded above by `K * t ^ q` for some `0 < q` with `q < 1`. -/
lemma Real.exists_power_upper_of_rpow_asymptotic {profile : ℝ → ℝ} {r c : ℝ}
    (hPos : ∀ᶠ t in 𝓝[>] 0, 0 < profile t)
    (hLimit : Filter.Tendsto profile (𝓝[>] 0) (𝓝 0)) (hc : c ≠ 0)
    (hAsymptotic : Filter.Tendsto (fun t ↦ profile t / t ^ r) (𝓝[>] 0) (𝓝 c)) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ᶠ t in 𝓝[>] 0, profile t ≤ K * t ^ q := by
  have hWindow : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  -- Positivity of the quotient forces the nonzero limit to be positive.
  have hcNonneg : 0 ≤ c := ge_of_tendsto hAsymptotic <|
    Filter.Eventually.mono (hPos.and hWindow) fun t ht ↦
      (div_pos ht.1 (Real.rpow_pos_of_pos ht.2.1 r)).le
  have hcPos := lt_of_le_of_ne hcNonneg (Ne.symm hc)
  have hHalf : c / 2 < c := half_lt_self hcPos
  have hLower : ∀ᶠ t in 𝓝[>] 0, c / 2 < profile t / t ^ r :=
    hAsymptotic.eventually (lt_mem_nhds hHalf)
  -- An exponent at most zero would keep the germ bounded away from zero.
  have hr : 0 < r := by
    by_contra! hr
    have hSmall : ∀ᶠ t in 𝓝[>] 0, profile t < c / 2 :=
      hLimit.eventually (gt_mem_nhds (half_pos hcPos))
    have hBoth : ∀ᶠ t in 𝓝[>] 0, t ∈ Set.Ioo 0 1 ∧
        c / 2 < profile t / t ^ r ∧ profile t < c / 2 := hWindow.and (hLower.and hSmall)
    obtain ⟨t, ht, hLo, hHi⟩ := hBoth.exists
    have hPower : 1 ≤ t ^ r := by
      rw [← Real.rpow_zero t]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hr
    have hScaled := (lt_div_iff₀ (Real.rpow_pos_of_pos ht.1 r)).mp hLo
    exact (not_lt_of_ge (le_trans (le_mul_of_one_le_right (half_pos hcPos).le hPower)
      hScaled.le)) hHi
  -- Lowering the positive exponent preserves an upper bound on `(0, 1)`.
  let q := min r (1 / 2 : ℝ)
  have hUpper : ∀ᶠ t in 𝓝[>] 0, profile t / t ^ r < c + 1 :=
    hAsymptotic.eventually (gt_mem_nhds (lt_add_one c))
  refine ⟨c + 1, q, add_pos hcPos zero_lt_one, lt_min hr (half_pos one_pos),
    (min_le_right r _).trans_lt (half_lt_self one_pos), ?_⟩
  filter_upwards [hWindow, hUpper] with t ht hHi
  exact ((div_lt_iff₀ (Real.rpow_pos_of_pos ht.1 r)).mp hHi).le.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
      (min_le_left r _)) (add_nonneg hcNonneg zero_le_one))

/-- A power upper bound on gap divided by a positive
near-minimal slope gives a uniform power lower bound after removing the slack. -/
private lemma Subdifferential.existsPowerBound_of_reciprocalSlope {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : E → EReal} {U : Set E}
    {v : ℝ → E} {a ε K q : ℝ} (hε : 0 < ε) (hK : 0 < K) (hq : 0 < q)
    (hPos : ∀ t ∈ Set.Ioo 0 ε, 0 < ‖v t‖)
    (hGrowth : ∀ᶠ t in 𝓝[>] 0, t / ‖v t‖ ≤ K * t ^ q)
    (hMinimal : ∀ t ∈ Set.Ioo 0 ε, ∀ y ∈ U, ∀ w ∈ frechet σ y,
      σ y = ((a + t : ℝ) : EReal) → ‖v t‖ ≤ ‖w‖ + t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ∀ y ∈ U, ∀ w ∈ frechet σ y,
      σ y = ((a + t : ℝ) : EReal) → (2 * K)⁻¹ * t ^ (1 - q) ≤ ‖w‖ := by
  -- Shrink the window to absorb the additive slack using `t ^ q → 0`.
  have hA : 0 < (2 * K)⁻¹ := inv_pos.mpr (mul_pos two_pos hK)
  have hAtZero : (0 : ℝ) ^ q < (2 * K)⁻¹ := by rwa [Real.zero_rpow hq.ne']
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ q < (2 * K)⁻¹ :=
    (((Real.continuous_rpow_const hq.le).continuousAt (x := 0)).eventually
      (gt_mem_nhds hAtZero)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (hGrowth.and hSmall)
  refine ⟨min r ε, lt_min hr hε, fun t ht y hy w hw hVal ↦ ?_⟩
  have htIn : t ∈ Set.Ioo 0 ε := ⟨ht.1, ht.2.trans_le (min_le_right ..)⟩
  have hEst := hWindow ⟨ht.1, ht.2.trans_le (min_le_left ..)⟩
  have hPowerPos := Real.rpow_pos_of_pos ht.1 (1 - q)
  have hSumPow : t ^ q * t ^ (1 - q) = t := by
    rw [← Real.rpow_add ht.1, add_sub_cancel, Real.rpow_one]
  have hSlack : t ≤ (2 * K)⁻¹ * t ^ (1 - q) := calc
    t = t ^ q * t ^ (1 - q) := hSumPow.symm
    _ ≤ (2 * K)⁻¹ * t ^ (1 - q) := mul_le_mul_of_nonneg_right hEst.2.le hPowerPos.le
  -- Invert the positive profile bound, then subtract the slack.
  have hDenPos : 0 < K * t ^ q := mul_pos hK (Real.rpow_pos_of_pos ht.1 q)
  have hLower : K⁻¹ * t ^ (1 - q) ≤ ‖v t‖ := by
    have hRearrange : t / (K * t ^ q) = K⁻¹ * t ^ (1 - q) := by
      rw [Real.rpow_sub ht.1, Real.rpow_one, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
      ring
    rw [← hRearrange, div_le_iff₀ hDenPos, mul_comm]
    exact (div_le_iff₀ (hPos t htIn)).mp hEst.1
  have hTwice : 2 * ((2 * K)⁻¹ * t ^ (1 - q)) = K⁻¹ * t ^ (1 - q) := by
    rw [mul_inv_rev]
    ring
  linarith [hMinimal t htIn y hy w hw hVal]

/-- A window of empty level fibers, or a bounded regular
near-minimal selection with power growth of the reciprocal slope, gives a uniform slope bound. -/
lemma Subdifferential.exists_power_bound_of_monotone_level_selection {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (chart : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {σ : E → EReal} {U : Set E} {a : ℝ} (hU : Bornology.IsBounded U)
    (hWindow : ∃ ε > (0 : ℝ),
      (∀ t ∈ Set.Ioo 0 ε, ¬ ∃ y ∈ U, σ y = ((a + t : ℝ) : EReal) ∧ (frechet σ y).Nonempty) ∨
      ∃ γ v : ℝ → E,
        (∀ t ∈ Set.Ioo 0 ε, γ t ∈ U) ∧
        (∀ t ∈ Set.Ioo 0 ε, σ (γ t) = ((a + t : ℝ) : EReal)) ∧
        (∀ t ∈ Set.Ioo 0 ε, v t ∈ frechet σ (γ t)) ∧
        (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ γ t) ∧
        (∀ i, MonotoneOn (fun t ↦ chart (γ t) i) (Set.Ioo 0 ε) ∨
          AntitoneOn (fun t ↦ chart (γ t) i) (Set.Ioo 0 ε)) ∧
        (MonotoneOn (fun t ↦ ‖v t‖) (Set.Ioo 0 ε) ∨ AntitoneOn (fun t ↦ ‖v t‖) (Set.Ioo 0 ε)) ∧
        (∀ t ∈ Set.Ioo 0 ε, ∀ y ∈ U, ∀ w ∈ frechet σ y,
          σ y = ((a + t : ℝ) : EReal) → ‖v t‖ ≤ ‖w‖ + t) ∧
        ((∀ᶠ t in 𝓝[>] 0, 0 < t / ‖v t‖) →
          Filter.Tendsto (fun t ↦ t / ‖v t‖) (𝓝[>] 0) (𝓝 0) →
          ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧
            ∀ᶠ t in 𝓝[>] 0, t / ‖v t‖ ≤ K * t ^ q)) :
    ∃ δ A θ : ℝ, 0 < δ ∧ 0 < A ∧ 0 < θ ∧ θ < 1 ∧
      ∀ t ∈ Set.Ioo 0 δ, ∀ y ∈ U, ∀ w ∈ frechet σ y,
        σ y = ((a + t : ℝ) : EReal) → A * t ^ θ ≤ ‖w‖ := by
  obtain ⟨ε, hε, hEmpty | hCurve⟩ := hWindow
  · -- There is no slope to test on an empty fiber.
    exact existsPowerBound_of_levelBehavior ⟨ε, hε, Or.inl hEmpty⟩
  · -- Compute the right limit, apply growth, and remove the selection slack.
    obtain ⟨γ, v, hPoints, hLevel, hFrechet, hDiff, hCoord, hMono, hMin, hGrowth⟩ := hCurve
    obtain ⟨M, hBall⟩ := hU.subset_ball 0
    have hBound (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) (i : ι) : |chart (γ t) i| ≤ M := calc
      |chart (γ t) i| ≤ ‖chart (γ t)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (chart (γ t)) i
      _ = ‖γ t‖ := chart.norm_map _
      _ ≤ M := (mem_ball_zero_iff.mp (hBall (hPoints t ht))).le
    obtain ⟨hPos, hLimit⟩ :=
      tendsto_levelGap_div_norm chart hε hLevel hFrechet hDiff hBound hCoord hMono
    have hNearDivPos : ∀ᶠ t in 𝓝[>] 0, 0 < t / ‖v t‖ :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hε) (fun t ht ↦ div_pos ht.1 (hPos t ht))
    obtain ⟨K, q, hK, hq, hqOne, hPower⟩ := hGrowth hNearDivPos hLimit
    obtain ⟨δ, hδ, hSlope⟩ := existsPowerBound_of_reciprocalSlope hε hK hq hPos hPower hMin
    exact ⟨δ, (2 * K)⁻¹, 1 - q, hδ, inv_pos.mpr (mul_pos two_pos hK),
      sub_pos.mpr hqOne, sub_lt_self 1 hq, hSlope⟩

/-- On a real value fiber the Fréchet bound can be tested at
the affine level `a + t` instead of using the extended-real value gap. -/
lemma KurdykaLojasiewicz.atWith_of_frechet_level_power_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → WithTop ℝ} {z₀ : E}
    (hz₀ : (Subdifferential.limitingOnDomain F z₀).Nonempty) {U : Set E}
    (hU : IsOpen U) (hzU : z₀ ∈ U)
    (hBound : ∀ a : ℝ, F z₀ = (a : WithTop ℝ) →
      ∃ ε A θ : ℝ, 0 < ε ∧ 0 < A ∧ 0 < θ ∧ θ < 1 ∧
        ∀ t ∈ Set.Ioo 0 ε, ∀ y ∈ U, ∀ v ∈ Subdifferential.frechet (WithBot.some ∘ F) y,
          (WithBot.some ∘ F : E → EReal) y = ((a + t : ℝ) : EReal) → A * t ^ θ ≤ ‖v‖) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      KurdykaLojasiewicz.AtWith (WithBot.some ∘ F) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  -- Membership in the respective subdifferentials makes both values finite.
  have hFinite : F z₀ < ⊤ := by
    obtain ⟨_, hv₀⟩ := hz₀
    exact (Subdifferential.mem_limitingOnDomain_iff.mp hv₀).1
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hFinite.ne
  obtain ⟨ε, A, θ, hε, hA, hθ, hθ', hLevel⟩ := hBound a ha.symm
  refine KurdykaLojasiewicz.atWith_of_frechet_power_bound hz₀ ⟨U, ε, A, θ, hU, hzU, hε, hA, hθ, hθ', ?_⟩
  intro y hy v hv ht htε
  have hyFin : F y < ⊤ := WithBot.coe_lt_coe.mp (Subdifferential.mem_frechet_iff.mp hv).2.1
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hyFin.ne
  have ha' : (WithBot.some ∘ F : E → EReal) z₀ = (a : EReal) := congrArg WithBot.some ha.symm
  have hb' : (WithBot.some ∘ F : E → EReal) y = (b : EReal) := congrArg WithBot.some hb.symm
  have hGap : b - a ∈ Set.Ioo 0 ε := by
    simpa only [Set.mem_Ioo, ha', hb', EReal.toReal_coe] using And.intro ht htε
  have hSum : a + (b - a) = b := by ring
  have hLevelVal : (WithBot.some ∘ F : E → EReal) y = ((a + (b - a) : ℝ) : EReal) := by
    rw [hSum, hb']
  simpa only [ha', hb', EReal.toReal_coe] using hLevel (b - a) hGap y hy v hv hLevelVal
