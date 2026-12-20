/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.HyperbolicBounds
public import ReasLib.Analysis.Meromorphic.Residue
import ReasLib.Analysis.Meromorphic.SimplePole

/-!
# Fourier kernels for the truncated exponential

We use the periodic and corrected kernels of Chirre and Helfgott, §4. Their
poles form one translated lattice. The multiplier for the correction is
affine along that lattice, so a single formula measures the cancellation
in every linear combination of the kernels.
-/

@[expose] public section
noncomputable section

open Real Filter Topology Complex ComplexConjugate

namespace ExponentialKernel

/-- Regularized Bernoulli kernel. The signs ±1 give the upper and lower kernels. -/
def B (ε : ℝ) (s : ℂ) : ℂ := mulCoth (s / 2) + s * ε / 2

@[simp] theorem B_zero (ε : ℝ) : B ε 0 = 1 := by simp [B]

theorem B_of_ne_zero {s : ℂ} (ε : ℝ) (hs : s ≠ 0) :
    B ε s = s * (coth (s / 2) + ε) / 2 := by
  rw [B, mulCoth_of_ne_zero (div_ne_zero hs two_ne_zero)]
  ring

theorem B_conj (ε : ℝ) (z : ℂ) : conj (B ε z) = B ε (conj z) := by
  simp [B, mulCoth, coth_conj, map_ofNat]

@[simp] theorem B_im_eq_zero (ε t : ℝ) : (B ε t).im = 0 := by
  have h := congrArg im (B_conj ε t)
  simp only [conj_im, conj_ofReal] at h
  linarith

theorem B.analyticAt_ofReal (ε t : ℝ) : AnalyticAt ℂ (B ε) (t : ℂ) := by
  refine ((analyticAt_mulCoth ?_).comp (f := fun z : ℂ ↦ z / 2) (by fun_prop)).add (by fun_prop)
  intro h
  apply sinh_ne_zero_of_re_ne_zero
  simp_all

theorem B.continuous_ofReal (ε : ℝ) : Continuous (fun t : ℝ ↦ B ε (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (B.analyticAt_ofReal ε t).continuousAt.comp Complex.continuous_ofReal.continuousAt

/-- Control of the centered difference, uniform in the tilt ε. -/
theorem norm_B_sub_centered_le {s t : ℂ} (ε : ℝ) (hs : |s.im| ≤ π / 2) (ht : |t.im| ≤ π / 2) :
    ‖B ε s - B ε t - (s - t) * ε / 2‖ ≤ ‖s - t‖ / 2 := by
  have h {z : ℂ} (hz : |z.im| ≤ π / 2) : |(z / 2).im| ≤ π / 4 := by
    rw [div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  convert norm_mulCoth_sub_le (h hs) (h ht) using 1
  · unfold B
    congr 1
    ring
  · rw [← sub_div, norm_div, Complex.norm_ofNat]

theorem norm_B_sub_le {ε : ℝ} (hε : |ε| ≤ 1) {s t : ℂ}
    (hs : |s.im| ≤ π / 2) (ht : |t.im| ≤ π / 2) : ‖B ε s - B ε t‖ ≤ ‖s - t‖ := by
  have h := norm_sub_norm_le (B ε s - B ε t) ((s - t) * ε / 2)
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_ofNat] at h
  nlinarith [norm_B_sub_centered_le ε hs ht, norm_nonneg (s - t)]

private theorem B_real_bounds (ε : ℝ) {x y : ℝ} (h : x ≤ y) :
    |(B ε y).re - (B ε x).re - (y - x) * ε / 2| ≤ (y - x) / 2 := by
  have hp (t : ℝ) : |(t : ℂ).im| ≤ π / 2 := by simp; positivity
  have hb := (abs_re_le_norm _).trans (norm_B_sub_centered_le ε (hp y) (hp x))
  simpa [← ofReal_sub, abs_of_nonneg (sub_nonneg.mpr h)] using hb

theorem B_plus_mono : Monotone (fun t : ℝ ↦ (B 1 t).re) := fun _ _ h ↦ by
  linarith [(abs_le.mp (B_real_bounds 1 h)).1]

theorem B_minus_mono : Antitone (fun t : ℝ ↦ (B (-1) t).re) := fun _ _ h ↦ by
  linarith [(abs_le.mp (B_real_bounds (-1) h)).2]

/-- Periodic part of the Fourier kernel. -/
def Phi_circ (ν ε : ℝ) (z : ℂ) : ℂ := (1 / 2) * (coth ((-2 * π * I * z + ν) / 2) + ε)

/-- The correction term normalized to vanish at zero. -/
def Phi_star (ν ε : ℝ) (z : ℂ) : ℂ :=
  (B ε (-2 * π * I * z + ν) - B ε ν) / (2 * π * I)

@[simp] theorem Phi_star_zero (ν ε : ℝ) : Phi_star ν ε 0 = 0 := by simp [Phi_star]

theorem Phi_circ_conj_neg (ν ε : ℝ) (z : ℂ) :
    Phi_circ ν ε (-conj z) = conj (Phi_circ ν ε z) := by
  simp [Phi_circ, coth_conj, map_ofNat]

theorem Phi_star_conj_neg (ν ε : ℝ) (z : ℂ) :
    Phi_star ν ε (-conj z) = -conj (Phi_star ν ε z) := by
  simp [Phi_star, B_conj, map_ofNat, div_neg]

theorem Phi_circ.meromorphic (ν ε : ℝ) : Meromorphic (Phi_circ ν ε) := by
  intro z
  unfold Phi_circ coth
  simp_rw [Complex.tanh_eq_sinh_div_cosh]
  fun_prop

theorem Phi_star.meromorphic (ν ε : ℝ) : Meromorphic (Phi_star ν ε) := by
  intro z
  unfold Phi_star B mulCoth coth
  simp_rw [Complex.tanh_eq_sinh_div_cosh]
  fun_prop

theorem w_re (ν : ℝ) (z : ℂ) : (-2 * π * I * z + ν).re = 2 * π * z.im + ν := by
  simp

/-- The row of possible poles. -/
def pole (ν : ℝ) (n : ℤ) : ℂ := n - I * ν / (2 * π)

@[simp] theorem pole_re (ν : ℝ) (n : ℤ) : (pole ν n).re = n := by
  simp [pole, div_re]

@[simp] theorem pole_im (ν : ℝ) (n : ℤ) : (pole ν n).im = -ν / (2 * π) := by
  simp [pole, div_im]
  field_simp [Real.pi_ne_zero]

private theorem shift (ν : ℝ) (n : ℤ) (z : ℂ) :
    (-2 * π * I * z + ν) / 2 = -π * I * (z - pole ν n) + π * I * (-n) := by
  unfold pole
  field_simp [Real.pi_ne_zero]
  ring_nf
  simp

theorem arg_eq_iff (ν : ℝ) (n : ℤ) (z : ℂ) :
    (-2 * π * I * z + ν) / 2 = π * I * (-n) ↔ z = pole ν n := by
  rw [shift ν n z]
  simp [Real.pi_ne_zero, sub_eq_zero]

theorem Phi_circ.periodic (ν ε : ℝ) (z : ℂ) (n : ℤ) :
    Phi_circ ν ε (z - n) = Phi_circ ν ε z := by
  unfold Phi_circ coth
  rw [show (-2 * π * I * (z - n) + ν) / 2 =
    (-2 * π * I * z + ν) / 2 + π * I * n by ring, tanh_add_int_mul_pi_I]

private theorem arg_eq_zero_iff (ν : ℝ) (z : ℂ) :
    -2 * π * I * z + ν = 0 ↔ z = pole ν 0 := by
  simpa using arg_eq_iff ν 0 z

private theorem sinh_zero {ν : ℝ} {z : ℂ}
    (h : Complex.sinh ((-2 * π * I * z + ν) / 2) = 0) : ∃ n : ℤ, z = pole ν n := by
  obtain ⟨k, hk⟩ := (sinh_zero_iff _).mp h
  refine ⟨-k, (arg_eq_iff _ _ _).mp ?_⟩
  rw [hk]
  push_cast
  ring

theorem Phi_circ.analyticAt_of_not_pole (ν ε : ℝ) (z : ℂ) (h : ∀ n, z ≠ pole ν n) :
    AnalyticAt ℂ (Phi_circ ν ε) z := by
  refine analyticAt_const.mul (AnalyticAt.add ?_ analyticAt_const)
  refine (analyticAt_coth ?_).comp (f := fun z : ℂ ↦ (-2 * π * I * z + ν) / 2) (by fun_prop)
  exact fun he ↦ (sinh_zero he).elim h

theorem Phi_star.analyticAt_of_not_pole_nz (ν ε : ℝ) (z : ℂ)
    (h : ∀ n, n ≠ 0 → z ≠ pole ν n) : AnalyticAt ℂ (Phi_star ν ε) z := by
  unfold Phi_star B
  refine ((AnalyticAt.add ?_ (by fun_prop)).sub analyticAt_const).div analyticAt_const
    (by simp [Real.pi_ne_zero])
  refine (analyticAt_mulCoth ?_).comp (f := fun z : ℂ ↦ (-2 * π * I * z + ν) / 2) (by fun_prop)
  intro hn he
  obtain ⟨n, rfl⟩ := sinh_zero he
  exact h n (by rintro rfl; exact hn (by rw [(arg_eq_zero_iff ν _).mpr rfl, zero_div])) rfl

theorem Phi_circ.analyticAt_of_im_ne_pole (ν ε : ℝ) (z : ℂ) (hz : z.im ≠ -ν / (2 * π)) :
    AnalyticAt ℂ (Phi_circ ν ε) z :=
  Phi_circ.analyticAt_of_not_pole ν ε z fun n hn ↦ hz (hn ▸ pole_im ν n)

theorem Phi_star.analyticAt_of_im_ne_pole (ν ε : ℝ) (z : ℂ) (hz : z.im ≠ -ν / (2 * π)) :
    AnalyticAt ℂ (Phi_star ν ε) z :=
  Phi_star.analyticAt_of_not_pole_nz ν ε z fun n _ hn ↦ hz (hn ▸ pole_im ν n)

theorem Phi_circ.analyticAt_of_im_nonneg (ν ε : ℝ) (z : ℂ) (hν : 0 < ν) (hz : 0 ≤ z.im) :
    AnalyticAt ℂ (Phi_circ ν ε) z :=
  Phi_circ.analyticAt_of_im_ne_pole ν ε z
    ((div_neg_of_neg_of_pos (neg_lt_zero.mpr hν) (by positivity)).trans_le hz).ne'

theorem Phi_star.analyticAt_of_im_nonneg (ν ε : ℝ) (z : ℂ) (hν : 0 < ν) (hz : 0 ≤ z.im) :
    AnalyticAt ℂ (Phi_star ν ε) z :=
  Phi_star.analyticAt_of_im_ne_pole ν ε z
    ((div_neg_of_neg_of_pos (neg_lt_zero.mpr hν) (by positivity)).trans_le hz).ne'

theorem B_eq_mul (ν ε : ℝ) (z : ℂ) (hz : -2 * π * I * z + ν ≠ 0) :
    B ε (-2 * π * I * z + ν) = (-2 * π * I * z + ν) * Phi_circ ν ε z := by
  rw [B_of_ne_zero _ hz, Phi_circ]
  ring

theorem Phi_star.sub_int (ν ε : ℝ) (z : ℂ) (n : ℤ)
    (hz : -2 * π * I * z + ν ≠ 0) (hn : -2 * π * I * (z - n) + ν ≠ 0) :
    Phi_star ν ε (z - n) = Phi_star ν ε z + n * Phi_circ ν ε z := by
  rw [Phi_star, Phi_star, B_eq_mul _ _ _ hz, B_eq_mul _ _ _ hn, Phi_circ.periodic]
  field_simp [Real.pi_ne_zero]
  ring

/-- A whole vertical strip admits the same bound as the imaginary axis. -/
theorem norm_Phi_star_le {ε : ℝ} (hε : |ε| ≤ 1) (ν : ℝ) {z : ℂ} (hz : |z.re| ≤ 1 / 4) :
    ‖Phi_star ν ε z‖ ≤ ‖z‖ := by
  have h : |(-2 * π * I * z + ν).im| ≤ π / 2 := by
    simp only [add_im, mul_im, mul_re, neg_re, neg_im, ofReal_im, ofReal_re, I_im, I_re,
      re_ofNat, im_ofNat, mul_zero, mul_one, zero_add, add_zero, sub_zero]
    rw [abs_le]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hz
    constructor <;> nlinarith [Real.pi_pos]
  rw [Phi_star, norm_div, div_le_iff₀ (by simp; positivity)]
  apply (norm_B_sub_le hε h (by simp; positivity)).trans
  rw [add_sub_cancel_right, neg_mul, neg_mul, norm_mul, norm_neg, mul_comm]

theorem Phi_circ.tendsto (ν ε : ℝ) (n : ℤ) :
    Tendsto (fun z ↦ (z - pole ν n) * Phi_circ ν ε z) (𝓝[≠] (pole ν n)) (𝓝 (I / (2 * π))) := by
  let p := pole ν n
  let u (z : ℂ) := -π * I * (z - p)
  have hu : u p = 0 := by simp [u]
  have hg : ContinuousAt (fun z ↦ I / (2 * π) * mulCoth (u z) + (z - p) * ε / 2) p := by
    have hm : ContinuousAt mulCoth (u p) := hu ▸ analyticAt_mulCoth_zero.continuousAt
    exact (continuousAt_const.mul (hm.comp (by unfold u; fun_prop))).add (by fun_prop)
  apply Tendsto.congr' _ (show Tendsto _ (𝓝[≠] p) (𝓝 (I / (2 * π))) from
    (by simpa only [hu, mulCoth_zero, mul_one, sub_self, zero_mul, zero_div, add_zero] using
      hg.continuousWithinAt (s := {p}ᶜ) |>.tendsto))
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : u z ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) (sub_ne_zero.mpr hz)
  have hc : coth ((-2 * π * I * z + ν) / 2) = coth (u z) := by
    rw [shift ν n z, coth, coth, ← Int.cast_neg, tanh_add_int_mul_pi_I]
  rw [mulCoth_of_ne_zero hn, Phi_circ, hc]
  rw [← mul_assoc, show I / (2 * π) * u z = (z - p) / 2 by
    unfold u; field_simp [Real.pi_ne_zero]; ring_nf; simp [sub_eq_add_neg]]
  change _ = (z - p) * _
  ring

theorem Phi_star.tendsto (ν ε : ℝ) (n : ℤ) :
    Tendsto (fun z ↦ (z - pole ν n) * Phi_star ν ε z) (𝓝[≠] (pole ν n)) (𝓝 (-I * n / (2 * π))) := by
  let p := pole ν n
  let w (z : ℂ) := -2 * π * I * z + ν
  have hw : w p = -2 * π * I * n := by
    have h := (arg_eq_iff ν n p).mpr rfl
    change w p / 2 = _ at h
    rw [(div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp h]
    ring
  have ht : Tendsto w (𝓝[≠] p) (𝓝 (w p)) :=
    (show ContinuousAt w p by unfold w; fun_prop).continuousWithinAt
  have hd : Tendsto (fun z ↦ z - p) (𝓝[≠] p) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h := ((ht.mul (Phi_circ.tendsto ν ε n)).sub
    (hd.mul_const (B ε ν))).div_const (2 * π * I)
  rw [hw, zero_mul, sub_zero, show -2 * π * I * n * (I / (2 * π)) / (2 * π * I) =
    -I * n / (2 * π) by field_simp [Real.pi_ne_zero]] at h
  apply h.congr'
  have he : ∀ᶠ z in 𝓝[≠] p, z ≠ pole ν 0 := by
    rcases eq_or_ne p (pole ν 0) with he | he
    · rw [he]
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with z hz
  rw [Phi_star, B_eq_mul ν ε z (mt (arg_eq_zero_iff ν z).mp hz)]
  unfold w p
  ring

theorem Phi_circ.residue (ν ε : ℝ) (n : ℤ) :
    _root_.residue (Phi_circ ν ε) (pole ν n) = I / (2 * π) :=
  (Phi_circ.meromorphic ν ε _).residue_eq_of_tendsto (Phi_circ.tendsto ν ε n)

theorem Phi_star.residue (ν ε : ℝ) (n : ℤ) :
    _root_.residue (Phi_star ν ε) (pole ν n) = -I * n / (2 * π) :=
  (Phi_star.meromorphic ν ε _).residue_eq_of_tendsto (Phi_star.tendsto ν ε n)

/-- All combinations share the same potential poles. -/
def combination (ν ε : ℝ) (a b : ℂ) (z : ℂ) : ℂ := a * Phi_circ ν ε z + b * Phi_star ν ε z

theorem combination.meromorphic (ν ε : ℝ) (a b : ℂ) : Meromorphic (combination ν ε a b) :=
  fun z ↦ ((MeromorphicAt.const a z).mul (Phi_circ.meromorphic ν ε z)).add
    ((MeromorphicAt.const b z).mul (Phi_star.meromorphic ν ε z))

theorem combination.tendsto (ν ε : ℝ) (a b : ℂ) (n : ℤ) :
    Tendsto (fun z ↦ (z - pole ν n) * combination ν ε a b z)
      (𝓝[≠] (pole ν n)) (𝓝 ((a - n * b) * I / (2 * π))) := by
  convert ((Phi_circ.tendsto ν ε n).const_mul a).add
    ((Phi_star.tendsto ν ε n).const_mul b) using 2
  · unfold combination
    ring
  · ring

theorem combination.residue (ν ε : ℝ) (a b : ℂ) (n : ℤ) :
    _root_.residue (combination ν ε a b) (pole ν n) = (a - n * b) * I / (2 * π) :=
  (combination.meromorphic ν ε a b _).residue_eq_of_tendsto (combination.tendsto ν ε a b n)

theorem combination.cancel_iff (ν ε : ℝ) (a b : ℂ) (n : ℤ) :
    0 ≤ meromorphicOrderAt (combination ν ε a b) (pole ν n) ↔ a = n * b := by
  rw [(combination.meromorphic ν ε a b _).order_nonneg_iff_tendsto_sub_mul_zero]
  have h := combination.tendsto ν ε a b n
  refine ⟨fun ht ↦ ?_, fun he ↦ by simpa [he] using h⟩
  simpa [Real.pi_ne_zero, sub_eq_zero] using tendsto_nhds_unique h ht

theorem combination.poles (ν ε : ℝ) (a b z : ℂ) :
    meromorphicOrderAt (combination ν ε a b) z < 0 ↔ ∃ n, z = pole ν n ∧ a ≠ n * b := by
  by_cases h : ∃ n, z = pole ν n
  · obtain ⟨n, rfl⟩ := h
    rw [← not_le, cancel_iff]
    refine ⟨fun hn ↦ ⟨n, rfl, hn⟩, ?_⟩
    rintro ⟨m, hm, hn⟩
    have he : n = m := by simpa using congrArg re hm
    exact he.symm ▸ hn
  · push Not at h
    have ha : AnalyticAt ℂ (combination ν ε a b) z :=
      (analyticAt_const.mul (Phi_circ.analyticAt_of_not_pole _ _ _ h)).add
        (analyticAt_const.mul (Phi_star.analyticAt_of_not_pole_nz _ _ _ fun n _ ↦ h n))
    exact iff_of_false (not_lt.mpr ha.meromorphicOrderAt_nonneg) fun ⟨n, he, _⟩ ↦ h n he

theorem combination.simple (ν ε : ℝ) (a b z : ℂ) :
    meromorphicOrderAt (combination ν ε a b) z = -1 ↔ ∃ n, z = pole ν n ∧ a ≠ n * b := by
  refine ⟨fun h ↦ (poles ν ε a b z).mp (h ▸ by decide), ?_⟩
  rintro ⟨n, rfl, hn⟩
  exact (combination.meromorphic ν ε a b _).order_eq_neg_one_iff_tendsto_sub_mul.mpr
    ⟨_, by simp [Real.pi_ne_zero, sub_ne_zero.mpr hn], combination.tendsto ν ε a b n⟩

/-- Uniform growth on either side of the pole row. The offset ν may vary
over an arbitrary compact set. -/
theorem uniform_bounds {K : Set ℝ} (hK : IsCompact K) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν ∈ K, ∀ z : ℂ, δ ≤ |2 * π * z.im + ν| →
      ‖Phi_circ ν ε z‖ ≤ C ∧ ‖Phi_star ν ε z‖ ≤ C * (‖z‖ + 1) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (B.continuous_ofReal ε).continuousOn
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (f := fun x : ℝ ↦ (x : ℂ))
    Complex.continuous_ofReal.continuousOn
  let A := (1 + 1 / (δ / 2) + |ε|) / 2
  have ha : 0 < A := by unfold A; positivity
  let D := (|N| * A + |M|) / (2 * π)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨A + D, by positivity, fun ν hν z hz ↦ ?_⟩
  have hr : δ / 2 ≤ |((-2 * π * I * z + ν) / 2).re| := by
    rw [div_ofNat_re, w_re, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hc : ‖Phi_circ ν ε z‖ ≤ A := by
    rw [Phi_circ, norm_mul, norm_div, norm_one, Complex.norm_ofNat, one_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ zero_le_two
    exact (norm_add_le _ _).trans (add_le_add (norm_coth_le (by positivity) hr)
      (by simp))
  have hw : -2 * π * I * z + ν ≠ 0 := by
    intro he
    rw [he] at hr
    simp at hr
    linarith
  refine ⟨hc.trans (le_add_of_nonneg_right hd), ?_⟩
  rw [Phi_star, B_eq_mul ν ε z hw, norm_div, norm_mul (2 * (π : ℂ)), norm_I, mul_one,
    norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hn : ‖-2 * π * I * z + ν‖ ≤ 2 * π * ‖z‖ + |N| := by
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_)
      ((hN ν hν).trans (le_abs_self _)))
    simp
  calc
    _ ≤ ((2 * π * ‖z‖ + |N|) * A + |M|) / (2 * π) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((hM ν hν).trans (le_abs_self _)))
      rw [norm_mul]
      exact mul_le_mul hn hc (norm_nonneg _) (by positivity)
    _ = A * ‖z‖ + D := by unfold D; field_simp; ring
    _ ≤ _ := by nlinarith [norm_nonneg z]

end ExponentialKernel
