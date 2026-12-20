/-
Integration reference: https://github.com/math-inc/strongpnt
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.PrimeNumberTheoremAnd.MellinContour

/-!
# The three estimates for a single Mellin contour shift

The upper tail uses two powers of decay. On the finite edges one power
suffices and the bound is independent of the smoothing width. In particular,
the left edge costs only a logarithm, including when its real part is fixed.
-/

open Complex Real MeasureTheory Set Filter
open scoped Chebyshev

namespace PrimeNumberTheoremAnd.MellinKernel

local notation "ζ" => riemannZeta

variable (k : MellinKernel)

private theorem norm_integrand {ε X : ℝ} (hX : 0 < X) (z : ℂ) :
    ‖SmoothedChebyshevIntegrand k.ν ε X z‖ = ‖logDeriv ζ z‖ *
      ‖mellin (fun x ↦ (Smooth1 k.ν ε x : ℂ)) z‖ * X ^ z.re := by
  simp only [SmoothedChebyshevIntegrand, logDeriv_apply, Complex.norm_mul, neg_div, norm_neg,
    norm_cpow_eq_rpow_re_of_pos hX]

/-- On the infinite tails we retain the extra power of decay furnished
by differentiating the kernel once. -/
theorem exists_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {X ε T : ℝ}, 3 < X → ε ∈ Ioo 0 1 → 0 < T →
    let b := 1 + (Real.log X)⁻¹
    let f := SmoothedChebyshevIntegrand k.ν ε X
    ‖∫ t : ℝ in Ici T, f (b + t * I)‖ ≤ C * X * Real.log X / (ε * T) := by
  obtain ⟨M, hM, hm⟩ := MellinOfSmooth1b k.smooth k.supp
  obtain ⟨D, hD, hd⟩ := riemannZeta.exists_logDeriv_le_inv_add
  refine ⟨(1 + D) * M * Real.exp 1, by positivity, fun {X ε T} hX hε hT ↦ ?_⟩
  intro b f
  obtain ⟨hb, hx⟩ := right_edge hX
  have hX₀ : 0 < X := by linarith
  have he := hε.1
  have hl := Real.one_lt_log_of_three_le hX.le
  have hl₀ := zero_lt_one.trans hl
  let K := (1 + D) * Real.log X * M * ε⁻¹ * (X * Real.exp 1)
  have hK : 0 ≤ K := by unfold K; positivity
  have hbound (t : ℝ) :
      ‖f (b + t * I)‖ ≤ K * (‖b + t * I‖ ^ 2)⁻¹ := by
    let z := (b : ℂ) + t * I
    have hz : z.re = b := by simp [z]
    have h₁ : ‖logDeriv ζ z‖ ≤ (1 + D) * Real.log X := by
      refine (hd z (hz.symm ▸ hb.1)).trans ?_
      rw [hz, show b = _ from rfl, add_sub_cancel_left, inv_inv, add_mul, one_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hD hl.le)
    have h₂ := hm z (by rw [hz]; exact ⟨zero_lt_one.trans hb.1, hb.2⟩) ε hε
    change ‖SmoothedChebyshevIntegrand k.ν ε X z‖ ≤ K * (‖z‖ ^ 2)⁻¹
    rw [k.norm_integrand hX₀, hz, hx]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)) (by positivity))
    unfold K
    ring_nf
    exact le_rfl
  refine (norm_integral_Ici_vertical_le (f := f) (x := b) hK hT
    (fun t _ ↦ hbound t)).trans_eq ?_
  unfold K
  ring

/-- The same pointwise inequality works on all three finite edges. -/
private theorem norm_integrand_le {ε X H : ℝ} (hε : ε ∈ Ioo 0 1)
    (hX : 0 < X) {z : ℂ} (hz : z.re ∈ Ioc 0 2) (hd : ‖logDeriv ζ z‖ ≤ H) :
    ‖SmoothedChebyshevIntegrand k.ν ε X z‖ ≤ 4 * H * X ^ z.re / ‖z‖ := by
  rw [k.norm_integrand hX]
  have h := norm_mellin_smooth1_le k.smooth k.supp k.nonneg k.mass hz ⟨hε.1, hε.2.le⟩
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hd h (norm_nonneg _) ((norm_nonneg _).trans hd)) (by positivity)).trans_eq ?_
  ring

/-- Each horizontal edge has length less than two. -/
theorem horizontal_bound {ε X a T H : ℝ} (hε : ε ∈ Ioo 0 1) (hX : 3 < X)
    (ha : a ∈ Ico (1/2) 1) (hT : 0 < T) (hH : 0 ≤ H)
    (hd : ∀ z : ℂ, z.re ∈ Icc a 2 → |z.im| = T → ‖logDeriv ζ z‖ ≤ H) :
    ‖HIntegral (SmoothedChebyshevIntegrand k.ν ε X) a (1 + (Real.log X)⁻¹) T‖ ≤
      8 * Real.exp 1 * H * X / T := by
  let b := 1 + (Real.log X)⁻¹
  obtain ⟨hb, hx⟩ := right_edge hX
  have hab : a ≤ b := ha.2.le.trans hb.1.le
  have hX₀ : 0 < X := by linarith
  have ha₀ : 0 < a := by linarith [ha.1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const'
    (C := 4 * H * (X * Real.exp 1) / T) hab ?_).trans ?_
  · intro u hu
    let z := (u : ℂ) + T * I
    have hz : z.re ∈ Icc a 2 := by simpa [z] using And.intro hu.1 (hu.2.trans hb.2)
    have hi : |z.im| = T := by simp [z, abs_of_pos hT]
    refine (k.norm_integrand_le hε hX₀ ⟨ha₀.trans_le hz.1, hz.2⟩ (hd z hz hi)).trans ?_
    have h₁ : T ≤ ‖z‖ := hi ▸ abs_im_le_norm z
    have h₂ : X ^ z.re ≤ X * Real.exp 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa [z] using hu.2 :
        z.re ≤ 1 + (Real.log X)⁻¹)).trans_eq hx
    gcongr
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    refine (mul_le_mul_of_nonneg_left (show b - a ≤ 2 by linarith [hb.2]) (by positivity)).trans_eq ?_
    ring

/-- A reciprocal bound gives logarithmic growth on the left edge, with no
factor depending on the smoothing width. -/
theorem vertical_bound {ε X a T H : ℝ} (hε : ε ∈ Ioo 0 1) (hX : 3 < X)
    (ha : a ∈ Ico (1/2) 1) (hT : T ∈ Icc 0 X) (hH : 0 ≤ H)
    (hd : ∀ z : ℂ, z.re = a → |z.im| ≤ T → ‖logDeriv ζ z‖ ≤ H) :
    ‖∫ t in -T..T, SmoothedChebyshevIntegrand k.ν ε X (a + t * I)‖ ≤
      48 * H * X ^ a * Real.log X := by
  have hX₀ : 0 < X := by linarith
  refine (intervalIntegral.norm_integral_le_log_of_norm_le_div_one_add_abs
    (C := 12 * H * X ^ a) hT.1 ?_).trans ?_
  · intro t ht
    let z := (a : ℂ) + t * I
    have hz : z.re = a := by simp [z]
    have hi : z.im = t := by simp [z]
    have h₁ : 1 + |t| ≤ 3 * ‖z‖ := by
      rw [← hi]
      linarith [Complex.re_le_norm z, abs_im_le_norm z, ha.1]
    have h₂ : z.re ∈ Ioc 0 2 := by rw [hz]; constructor <;> linarith [ha.1, ha.2]
    refine (k.norm_integrand_le hε hX₀ h₂ (hd z hz (by rw [hi]; exact abs_le.mpr ht))).trans ?_
    rw [hz]
    calc
      _ = 12 * H * X ^ a / (3 * ‖z‖) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
  · have hlog : Real.log (1 + T) ≤ 2 * Real.log X := by
      have he : 1 + T ≤ X ^ 2 := by nlinarith [hT.2]
      simpa using Real.log_le_log (show 0 < 1 + T by linarith [hT.1]) he
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq ?_
    ring

/-- The contour estimate before choosing its height. The two balancing
conditions say that the tail is of smoothing size and the shifted power
is at most the same size. -/
theorem _root_.riemannZeta.LogDerivRegion.exists_psi_bound {A n m : ℝ} (hr : riemannZeta.LogDerivRegion A n m) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ {X ε T : ℝ}, 3 < X → ε ∈ Ioo 0 ε₀ → T ∈ Icc 3 X →
      ε ^ 2 * T = 1 → X ^ (1 - A / Real.log T ^ n) ≤ X * ε →
      ‖Chebyshev.psi X - X‖ ≤ C * (X * ε) * Real.log X ^ (m + 1) := by
  obtain ⟨k⟩ := exists_kernel
  obtain ⟨M, hM, hm⟩ := k.exists_tail_bound
  obtain ⟨B, hB, hb⟩ := hr.exists_edge_bounds
  obtain ⟨δ, D, hδ, hD, hd⟩ := k.mellin_one_le
  refine ⟨8 + 2 * M + 2 * (8 * Real.exp 1 * B) + 48 * B + D, by positivity,
    min 1 δ, lt_min zero_lt_one hδ, fun {X ε T} hX hε₀ hT he hx ↦ ?_⟩
  have hε : ε ∈ Ioo 0 1 := ⟨hε₀.1, hε₀.2.trans_le (min_le_left ..)⟩
  have ht : 0 < T := by linarith [hT.1]
  have hX₀ : 0 < X := ht.trans_le hT.2
  have he₀ := hε.1
  have hi : 1 / (ε * T) = ε := (div_eq_iff (by positivity : ε * T ≠ 0)).mpr
    (by rw [← mul_assoc, ← sq, he])
  have h₁ : 1 ≤ X * ε := by
    calc
      _ = ε ^ 2 * T := he.symm
      _ ≤ ε * X := mul_le_mul (by nlinarith [hε.2]) hT.2 ht.le he₀.le
      _ = X * ε := mul_comm ..
  let L := Real.log X
  let P := L ^ m
  let E := X * ε
  have hl : 1 < L := Real.one_lt_log_of_three_le hX.le
  have hl₀ := zero_lt_one.trans hl
  have hp : 1 ≤ P := Real.one_le_rpow hl.le (hr.nonneg.trans hr.growth)
  have hp₀ := zero_lt_one.trans_le hp
  have hep : 0 ≤ E := by unfold E; positivity
  have hpl : 1 ≤ P * L := one_le_mul_of_one_le_of_one_le hp hl.le
  let a := 1 - A / Real.log T ^ n
  let b := 1 + L⁻¹
  let f := SmoothedChebyshevIntegrand k.ν ε X
  let main := mellin (fun x ↦ (Smooth1 k.ν ε x : ℂ)) 1 * X
  obtain ⟨hh, hbound⟩ := hb T hT.1
  have ha : a ∈ Ico (1 / 2) 1 := hr.left_edge hT.1
  have edge (z : ℂ) (hz : z.re ∈ Icc a 2) (htz : |z.im| ≤ T)
      (hside : z.re = a ∨ |z.im| = T) : ‖logDeriv ζ z‖ ≤ B * P := by
    refine (hbound z hz htz hside).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith [hT.1]))
      (Real.log_le_log ht hT.2) (hr.nonneg.trans hr.growth)
  have tail : ‖∫ t : ℝ in Ici T, f (b + t * I)‖ ≤ M * E * (P * L) := by
    refine (hm hX hε ht).trans ?_
    calc
      _ = M * E * L := by unfold E L; rw [← one_div_mul_eq_div, hi]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hl₀.le hp) (by positivity)
  have hor : ‖HIntegral f a b T‖ ≤ (8 * Real.exp 1 * B) * E * (P * L) := by
    refine (k.horizontal_bound hε hX ha ht (H := B * P) (by positivity)
      (fun z hz h ↦ edge z hz h.le (.inr h))).trans ?_
    calc
      _ = (8 * Real.exp 1 * B) * E * P * ε := by
        unfold E
        rw [div_eq_iff ht.ne']
        linear_combination -(8 * Real.exp 1 * B * X * P) * he
      _ ≤ (8 * Real.exp 1 * B) * E * P * L := by gcongr; exact hε.2.le.trans hl.le
      _ = _ := by ring
  have ver : ‖∫ t in -T..T, f (a + t * I)‖ ≤ 48 * B * E * (P * L) := by
    refine (k.vertical_bound hε hX ha ⟨ht.le, hT.2⟩ (H := B * P) (by positivity)
      (fun z hz h ↦ edge z (by rw [hz]; exact ⟨le_rfl, by linarith [ha.2]⟩) h (.inl hz))).trans ?_
    calc
      _ ≤ 48 * (B * P) * E * L := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hl₀.le
      _ = _ := by ring
  have smooth : ‖SmoothedChebyshev k.ν ε X - ψ X‖ ≤ 8 * E * (P * L) := by
    refine (k.norm_smoothed_sub_psi_le hX hε).trans ?_
    calc
      _ ≤ (4 * E) * (2 * L) := mul_le_mul_of_nonneg_right
        (show 3 * X * ε + 1 ≤ 4 * (X * ε) by linarith) (by positivity)
      _ = 8 * E * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hl₀.le hp) (by positivity)
  have pole : ‖main - X‖ ≤ D * E * (P * L) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hpl)
    unfold main
    nth_rw 2 [← one_mul (X : ℂ)]
    rw [← sub_mul, Complex.norm_mul, norm_real, Real.norm_of_nonneg hX₀.le]
    exact (mul_le_mul_of_nonneg_right (hd ε ⟨he₀, hε₀.2.trans_le (min_le_right ..)⟩)
      hX₀.le).trans_eq (by unfold E; ring)
  have hshift := k.smoothedChebyshev_contour hε hX ⟨by linarith [ha.1], ha.2⟩ ht hh
  rw [← norm_real (ψ X - X), ofReal_sub, Real.rpow_add hl₀, Real.rpow_one]
  have htri : ‖(ψ X : ℂ) - X‖ ≤ ‖SmoothedChebyshev k.ν ε X - ψ X‖ +
      ‖SmoothedChebyshev k.ν ε X - main‖ + ‖main - X‖ := by
    rw [norm_sub_rev (SmoothedChebyshev k.ν ε X) (ψ X : ℂ), add_assoc]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
  refine htri.trans ((add_le_add (add_le_add smooth hshift) pole).trans ?_)
  refine (add_le_add (add_le_add le_rfl
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left tail zero_le_two)
      (mul_le_mul_of_nonneg_left hor zero_le_two)) ver)) le_rfl).trans_eq ?_
  change _ = _ * E * (P * L)
  ring

end PrimeNumberTheoremAnd.MellinKernel
