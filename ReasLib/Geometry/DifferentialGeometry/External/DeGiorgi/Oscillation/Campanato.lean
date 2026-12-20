/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.MeasureTheory.Measure.Haar.Campanato
import ReasLib.MeasureTheory.Measure.Haar.Radial
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Oscillation.BMO

/-!
# Chapter 02: Campanato and Holder Theory

This module packages the Campanato seminorm machinery and the equivalence with
Holder regularity.
-/

noncomputable section


open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Campanato Characterization of Hölder Spaces -/

/-- Admissible sub-balls of `Metric.ball x₀ R` for the Campanato seminorm. -/
def CampanatoBall (x₀ : E) (R : ℝ) :=
  {p : E × ℝ // 0 < p.2 ∧ p.2 ≤ R ∧ Metric.ball p.1 p.2 ⊆ Metric.ball x₀ R}

namespace CampanatoBall

def center {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : E := b.1.1

def radius {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : ℝ := b.1.2

lemma radius_pos {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : 0 < b.radius := b.2.1

lemma radius_le {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : b.radius ≤ R := b.2.2.1

lemma subset_ball {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) :
    Metric.ball b.center b.radius ⊆ Metric.ball x₀ R := b.2.2.2

end CampanatoBall

/-- The Campanato seminorm on a ball B_R(x₀):
sup_{B ⊆ B_R} ⨍_B |u - (u)_B|. -/
noncomputable def campanatoBallValue
    (u : E → ℝ) (α : ℝ) {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : ℝ :=
  (CampanatoBall.radius b)⁻¹ ^ α *
    ⨍ x in Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b),
      |u x - ⨍ z in Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b), u z| ∂volume

noncomputable def campanatoSeminorm (u : E → ℝ) (x₀ : E) (R : ℝ) (α : ℝ) : ℝ :=
  sSup (Set.range (campanatoBallValue u α (x₀ := x₀) (R := R)))

lemma campanatoBallValue_nonneg
    {u : E → ℝ} {α : ℝ} {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) :
    0 ≤ campanatoBallValue u α b := by
  exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr b.radius_pos.le) _)
    (average_nonneg fun _ => abs_nonneg _)

/-- Expanded local form of a Campanato bound on `Metric.ball x₀ R`. -/
def HasCampanatoBound (u : E → ℝ) (x₀ : E) (R α C : ℝ) : Prop :=
  ∀ b : CampanatoBall x₀ R,
    IntegrableOn u (Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b)) volume ∧
      campanatoBallValue u α b ≤ C

noncomputable def dyadicBallAverage (u : E → ℝ) (x : E) (ρ : ℝ) (n : ℕ) : ℝ :=
  ⨍ z in Metric.ball x (ρ / (2 : ℝ) ^ n), u z ∂volume

lemma HasCampanatoBound.mono {u : E → ℝ} {x₀ : E} {R α C D : ℝ}
    (h : HasCampanatoBound u x₀ R α C) (hCD : C ≤ D) :
    HasCampanatoBound u x₀ R α D :=
  fun b => ⟨(h b).1, (h b).2.trans hCD⟩

lemma HasCampanatoBound.integrableOn
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (b : CampanatoBall x₀ R) :
    IntegrableOn u (Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b)) volume :=
  (hcamp b).1

lemma HasCampanatoBound.ballValue_le
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (b : CampanatoBall x₀ R) :
    campanatoBallValue u α b ≤ C :=
  (hcamp b).2

lemma HasCampanatoBound.campanatoSeminorm_le
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (hR : 0 < R) :
    campanatoSeminorm u x₀ R α ≤ C := by
  let f : CampanatoBall x₀ R → ℝ := campanatoBallValue u α
  have hS_bdd : BddAbove (Set.range f) := ⟨C, by
    rintro t ⟨b, rfl⟩
    exact hcamp.ballValue_le b⟩
  have hS_nonempty : (Set.range f).Nonempty := by
    have hhalf : 0 < R / 2 := by positivity
    let b : CampanatoBall x₀ R :=
      ⟨(x₀, R / 2), ⟨hhalf, by linarith, Metric.ball_subset_ball (by linarith)⟩⟩
    exact ⟨f b, ⟨b, rfl⟩⟩
  simpa [campanatoSeminorm, f] using (csSup_le_iff hS_bdd hS_nonempty).2 (by
    rintro t ⟨b, rfl⟩
    exact hcamp.ballValue_le b)

lemma HasCampanatoBound.nonneg_of_pos
    {u : E → ℝ} {x₀ : E} {R α C : ℝ} (h : HasCampanatoBound u x₀ R α C) (hR : 0 < R) :
    0 ≤ C := by
  let b : CampanatoBall x₀ R := ⟨(x₀, R), hR, le_rfl, Set.Subset.rfl⟩
  exact (campanatoBallValue_nonneg b).trans (h.ballValue_le b)

lemma HasCampanatoBound.nonneg
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (_hα : 0 < α) (hR : 0 < R) (hcamp : HasCampanatoBound u x₀ R α C) :
    0 ≤ C := by
  exact hcamp.nonneg_of_pos hR

/-- A Hölder constant uniform over exponents at most one in the comparison term. -/
noncomputable def CCampanatoHolder (d : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (d + 1) * ((1 - 2 ^ (-α))⁻¹ + 2)

lemma closedBall_ae_eq_ball_of_pos (x : E) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall x r =ᵐ[volume] Metric.ball x r := by
  exact volume.closedBall_ae_eq_ball_of_pos x hr

lemma setAverage_closedBall_eq_ball_of_pos
    {u : E → ℝ} (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍ z in Metric.closedBall x r, u z ∂volume = ⨍ z in Metric.ball x r, u z ∂volume := by
  exact MeasureTheory.setAverage_congr (closedBall_ae_eq_ball_of_pos x hr)

lemma tendsto_dyadic_radius_nhdsWithin_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => ρ / (2 : ℝ) ^ n) atTop (𝓝[>] 0) := by
  exact Real.tendsto_div_two_pow_nhdsGT hρ

lemma ball_subset_ball_of_mem_ball_half
    {x₀ x : E} {R r : ℝ}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (_hr : 0 ≤ r) (hrR : r ≤ R / 2) :
    Metric.ball x r ⊆ Metric.ball x₀ R := by
  exact Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hx])

lemma closedBall_subset_ball_of_mem_ball_half
    {x₀ x : E} {R r : ℝ}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (_hr : 0 ≤ r) (hrR : r ≤ R / 2) :
    Metric.closedBall x r ⊆ Metric.ball x₀ R := by
  exact Metric.closedBall_subset_ball' (by linarith [Metric.mem_ball.mp hx])

lemma hasCampanatoBound_of_ballSubset
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    IntegrableOn u (Metric.ball x r) volume ∧
      r⁻¹ ^ α *
          ⨍ z in Metric.ball x r,
            |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C := by
  let b : CampanatoBall x₀ R := ⟨(x, r), ⟨hr, hrR, hsub⟩⟩
  exact hcamp b

lemma le_mul_rpow_of_inv_rpow_mul_le
    {a C r α : ℝ} (hr : 0 < r)
    (h : r⁻¹ ^ α * a ≤ C) :
    a ≤ C * r ^ α := by
  rw [Real.inv_rpow hr.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr _)] at h
  exact h.trans_eq (mul_comm _ _)

lemma HasCampanatoBound.isCampanatoOn
    {u : E → ℝ} {x₀ : E} {R α C : ℝ} (h : HasCampanatoBound u x₀ R α C) :
    IsCampanatoOn volume u x₀ R 1 α (C * volume.real (ball (0 : E) 1)) := by
  apply IsCampanatoOn.of_average
  intro x r hr hrR hs
  obtain ⟨hi, hosc⟩ := hasCampanatoBound_of_ballSubset h hr hrR hs
  exact ⟨hi, by simpa only [Real.norm_eq_abs] using le_mul_rpow_of_inv_rpow_mul_le hr hosc⟩

lemma abs_halfSubballAverage_sub_ballAverage_le
    {u : E → ℝ} {x c : E} {r : ℝ}
    (hr : 0 < r)
    (hsub : Metric.ball c (r / 2) ⊆ Metric.ball x r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball c (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
        ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
  have he : r / (r / 2) = 2 := by field_simp
  simpa only [finrank_euclideanSpace_fin, Real.norm_eq_abs, he] using
    hu_int.norm_setAverage_sub_setAverage_ball_le hr (half_pos hr) hsub

lemma abs_ballAverage_half_sub_ballAverage_le
    {u : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
        ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by
  exact abs_halfSubballAverage_sub_ballAverage_le hr
    (ball_subset_ball (half_le_self hr.le)) hu_int

/-- The center of the smaller ball may move. -/
lemma HasCampanatoBound.half_subball_le
    {u : E → ℝ} {x₀ : E} {R α C : ℝ} (hcamp : HasCampanatoBound u x₀ R α C)
    {x c : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : ball x r ⊆ ball x₀ R) (hc : ball c (r / 2) ⊆ ball x r) :
    |(⨍ z in ball c (r / 2), u z) - ⨍ z in ball x r, u z| ≤
      (2 : ℝ) ^ d * C * r ^ α := by
  have hC := hcamp.nonneg_of_pos (hr.trans_le hrR)
  simpa only [Real.dist_eq, campanatoFactor_one, finrank_euclideanSpace_fin] using
    hcamp.isCampanatoOn.dist_average_le le_rfl (mul_nonneg hC measureReal_nonneg) hr hrR
      hsub le_rfl hc

lemma abs_halfSubballAverage_sub_ballAverage_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hR : 0 < R) (hcamp : HasCampanatoBound u x₀ R α C)
    {c : E} (hsub : Metric.ball c (R / 2) ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball c (R / 2), u z ∂volume - ⨍ z in Metric.ball x₀ R, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * R ^ α := by
  exact hcamp.half_subball_le hR le_rfl Set.Subset.rfl hsub

lemma ballAverage_half_sub_ballAverage_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * r ^ α := by
  exact hcamp.half_subball_le hr hrR hsub (ball_subset_ball (half_le_self hr.le))

lemma ballAverage_sub_ballAverage_sameRadius_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x y : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hxy : dist x y ≤ r)
    (hxsub : Metric.ball x r ⊆ Metric.ball x₀ R)
    (hysub : Metric.ball y r ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball x r, u z ∂volume - ⨍ z in Metric.ball y r, u z ∂volume|
      ≤ (2 : ℝ) ^ (d + 1) * C * r ^ α := by
  have hC := hcamp.nonneg_of_pos (hr.trans_le hrR)
  rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, mul_assoc]
  simpa only [Real.dist_eq, campanatoFactor_one, finrank_euclideanSpace_fin, mul_assoc] using
    hcamp.isCampanatoOn.dist_average_same_radius_le le_rfl (mul_nonneg hC measureReal_nonneg)
      hr hrR hxsub hysub hxy

lemma dyadicBallAverage_step_le_campanato
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    |dyadicBallAverage u x ρ n - dyadicBallAverage u x ρ (n + 1)|
      ≤ (2 : ℝ) ^ d * C * (ρ / (2 : ℝ) ^ n) ^ α := by
  have hle : ρ / 2 ^ n ≤ ρ := div_le_self hρ.le (one_le_pow₀ (by norm_num))
  rw [abs_sub_comm, dyadicBallAverage, dyadicBallAverage, pow_succ, div_mul_eq_div_div]
  exact ballAverage_half_sub_ballAverage_le_campanato hcamp (by positivity)
    (hle.trans hρR) ((ball_subset_ball hle).trans hsub)

lemma dyadicBallAverage_step_le_geometric
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (_hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    dist (dyadicBallAverage u x ρ n) (dyadicBallAverage u x ρ (n + 1))
      ≤ ((2 : ℝ) ^ d * C * ρ ^ α) * ((2 : ℝ) ^ (-α)) ^ n := by
  exact Metric.dist_le_geometric_of_dyadic hρ (fun k => by
    rw [Real.dist_eq]
    exact dyadicBallAverage_step_le_campanato hcamp hρ hρR hsub k) n

lemma dyadicBallAverage_cauchy
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R) :
    CauchySeq (dyadicBallAverage u x ρ) := by
  exact cauchySeq_of_le_geometric (r := (2 : ℝ) ^ (-α))
    (C := (2 : ℝ) ^ d * C * ρ ^ α)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα))
    (dyadicBallAverage_step_le_geometric hα hcamp hρ hρR hsub)

noncomputable def dyadicBallAverageLimit
    (u : E → ℝ) (x : E) (ρ : ℝ) : ℝ :=
  limUnder atTop (dyadicBallAverage u x ρ)

lemma tendsto_dyadicBallAverageLimit
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R) :
    Tendsto (dyadicBallAverage u x ρ) atTop (𝓝 (dyadicBallAverageLimit u x ρ)) := by
  simpa [dyadicBallAverageLimit] using
    (dyadicBallAverage_cauchy hα hcamp hρ hρR hsub).tendsto_limUnder

lemma dyadicBallAverage_tail_le
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    dist (dyadicBallAverage u x ρ n) (dyadicBallAverageLimit u x ρ)
      ≤ (((2 : ℝ) ^ d * C * ρ ^ α) * ((2 : ℝ) ^ (-α)) ^ n) / (1 - (2 : ℝ) ^ (-α)) := by
  rw [mul_assoc ((2 : ℝ) ^ d * C), ← Real.div_two_pow_rpow hρ.le]
  exact Metric.dist_le_of_dyadic_steps hρ hα (fun k => by
    rw [Real.dist_eq]
    exact dyadicBallAverage_step_le_campanato hcamp hρ hρR hsub k)
    (tendsto_dyadicBallAverageLimit hα hcamp hρ hρR hsub) n

/-- At almost every point the dyadic limit recovers the original locally integrable function.
The starting radius need not fit in the domain. -/
lemma ae_eq_dyadicBallAverageLimit_of_integrableOn {u : E → ℝ} {s : Set E}
    (hi : IntegrableOn u s volume) (hs : IsOpen s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ x ∂volume.restrict s, dyadicBallAverageLimit u x ρ = u x := by
  filter_upwards [hi.ae_tendsto_setAverage_ball hs] with x hx
  exact (hx.comp (Real.tendsto_div_two_pow_nhdsGT hρ)).limUnder_eq

/-- On the inner ball, the dyadic Campanato average limit agrees a.e. with the original function. -/
@[deprecated_arg hα _hα (since := "2026-12-15")]
lemma ae_eq_dyadicBallAverageLimit_on_halfBall
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (_hα : 0 < α) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp) :
    ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R / 2)),
      dyadicBallAverageLimit u x (R / 2) = u x := by
  have hi : IntegrableOn u (ball x₀ (R / 2)) volume :=
    hcamp.integrableOn ⟨(x₀, R / 2), half_pos hR, half_le_self hR.le,
      ball_subset_ball (half_le_self hR.le)⟩
  exact ae_eq_dyadicBallAverageLimit_of_integrableOn hi isOpen_ball (half_pos hR)

/-- The dyadic representative agrees pointwise with the limit over all radii.
In particular it does not depend on the initial radius. -/
lemma HasCampanatoBound.dyadic_eq_preciseRepresentative
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ} (h : HasCampanatoBound u x₀ R α C)
    (hα : 0 < α) (hρ : 0 < ρ) (hx : x ∈ ball x₀ R) :
    dyadicBallAverageLimit u x ρ = preciseRepresentative volume u x := by
  have hC := h.nonneg_of_pos (dist_nonneg.trans_lt (mem_ball.mp hx))
  exact ((h.isCampanatoOn.tendsto_average le_rfl (mul_nonneg hC measureReal_nonneg) hα hx).comp
    (Real.tendsto_div_two_pow_nhdsGT hρ)).limUnder_eq

lemma HasCampanatoBound.dyadic_limit_holder_of_pos
    {u : E → ℝ} {x₀ : E} {R α C : ℝ} (hcamp : HasCampanatoBound u x₀ R α C)
    (hα : 0 < α) (hR : 0 < R) {x y : E}
    (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2)) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)| ≤
      (2 : ℝ) ^ (d + 1) * ((1 - 2 ^ (-α))⁻¹ + 2 ^ α) * C * ‖x - y‖ ^ α := by
  have hC := hcamp.nonneg_of_pos hR
  have hs : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  rw [hcamp.dyadic_eq_preciseRepresentative hα (half_pos hR) (hs hx),
    hcamp.dyadic_eq_preciseRepresentative hα (half_pos hR) (hs hy)]
  have h := hcamp.isCampanatoOn.dist_preciseRepresentative_le le_rfl
    (mul_nonneg hC measureReal_nonneg) hα hR hx hy
  rw [Real.dist_eq, campanatoFactor_one, finrank_euclideanSpace_fin, dist_eq_norm] at h
  exact h.trans_eq (by rw [pow_succ]; ring)

lemma HasCampanatoBound.dyadic_limit_holder
    {u : E → ℝ} {x₀ : E} {R α C : ℝ} (hcamp : HasCampanatoBound u x₀ R α C)
    (hα : 0 < α) (hR : 0 < R) {x y : E}
    (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2)) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)| ≤
      (2 : ℝ) ^ (d + 1) * ((1 - 2 ^ (-α))⁻¹ + 1) * 2 ^ α * C * ‖x - y‖ ^ α := by
  have hC := hcamp.nonneg_of_pos hR
  have hden := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hα))
  have htwo : 1 ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα.le
  refine (hcamp.dyadic_limit_holder_of_pos hα hR hx hy).trans ?_
  rw [mul_assoc ((2 : ℝ) ^ (d + 1)) _ (2 ^ α), add_mul, one_mul]
  gcongr
  exact le_mul_of_one_le_right (by positivity) htwo

lemma dyadicBallAverageLimit_holder
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C) {x y : E}
    (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2)) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)| ≤
      CCampanatoHolder d α * C * ‖x - y‖ ^ α := by
  have hC := hcamp.nonneg_of_pos hR
  have hpow : (2 : ℝ) ^ α ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le).trans_eq (Real.rpow_one _)
  refine (hcamp.dyadic_limit_holder_of_pos hα hR hx hy).trans ?_
  unfold CCampanatoHolder
  gcongr

@[deprecated_arg hsmall _hsmall (since := "2026-12-15")]
lemma dyadicBallAverageLimit_holder_small
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp)
    {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2))
    (hy : y ∈ Metric.ball x₀ (R / 2))
    (_hsmall : ‖x - y‖ ≤ R / 2) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
      ≤ CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
  exact dyadicBallAverageLimit_holder hα hα_le hR hcamp hx hy

@[deprecated_arg hlarge _hlarge (since := "2026-12-15")]
lemma dyadicBallAverageLimit_holder_large
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp)
    {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2))
    (hy : y ∈ Metric.ball x₀ (R / 2))
    (_hlarge : R / 2 ≤ ‖x - y‖) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
      ≤ CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
  exact dyadicBallAverageLimit_holder hα hα_le hR hcamp hx hy

/-- A Campanato bound determines a Hölder representative up to a.e. equality. -/
theorem campanato_implies_holder
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp) :
    ∃ v : E → ℝ,
      (∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), v x = u x) ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        |v x - v y| ≤ CCampanatoHolder d α * C_camp * ‖x - y‖ ^ α := by
  have hi : IntegrableOn u (ball x₀ R) volume :=
    hcamp.integrableOn ⟨(x₀, R), hR, le_rfl, Set.Subset.rfl⟩
  exact ⟨fun x => dyadicBallAverageLimit u x (R / 2),
    ae_eq_dyadicBallAverageLimit_of_integrableOn hi isOpen_ball (half_pos hR),
    fun _ hx _ hy => dyadicBallAverageLimit_holder hα hα_le hR hcamp hx hy⟩

lemma holder_hasCampanatoBound
    {u : E → ℝ} {x₀ : E} {R α C_hold : ℝ}
    (hα : 0 < α) (hC_hold : 0 ≤ C_hold)
    (hhold : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      |u x - u y| ≤ C_hold * ‖x - y‖ ^ α) :
    HasCampanatoBound u x₀ R α (C_hold * (2 : ℝ) ^ α) := by
  intro b
  have hr := b.radius_pos
  let B := ball b.center b.radius
  have h : HolderOnWith ⟨C_hold, hC_hold⟩ ⟨α, hα.le⟩ u B :=
    HolderOnWith.of_dist_le fun x hx y hy => by
      rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm]
      exact hhold x (b.subset_ball hx) y (b.subset_ball hy)
  have hd : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 2 * b.radius :=
    fun _ hx _ hy => (mem_ball.mp (ball_subset_ball_two_mul_of_mem hy hx)).le
  have hf : volume B ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨h.integrableOn_of_dist_le hα measurableSet_ball hf hd, ?_⟩
  have hav := h.meanOscillation_le_of_dist_le hα measurableSet_ball hf (by positivity) hd
  simp only [campanatoBallValue, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hav (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)).trans_eq ?_
  change b.radius⁻¹ ^ α * (C_hold * (2 * b.radius) ^ α) = _
  rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
    mul_left_comm, inv_mul_cancel₀ hr.ne', mul_one]

/-- A Hölder continuous function has controlled Campanato seminorm. -/
theorem holder_implies_campanato
    {u : E → ℝ} {x₀ : E} {R α C_hold : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hC_hold : 0 ≤ C_hold)
    (hhold : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      |u x - u y| ≤ C_hold * ‖x - y‖ ^ α) :
    campanatoSeminorm u x₀ R α ≤ C_hold * (2 : ℝ) ^ α := by
  exact (holder_hasCampanatoBound hα hC_hold hhold).campanatoSeminorm_le hR

end DeGiorgi
