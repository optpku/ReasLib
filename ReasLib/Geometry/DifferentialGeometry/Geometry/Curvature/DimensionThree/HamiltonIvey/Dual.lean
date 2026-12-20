/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Region
import ReasLib.Analysis.Calculus.InverseFunction
import ReasLib.Analysis.Calculus.Deriv.Clamp

/-! # Dual coordinates for the Hamilton–Ivey barrier -/

/-!
Writing C = K/(1+2Kt), the logarithmic barrier has slope s at X = C exp(s+2)
and height C exp(s+2)(s−1). Its intersection with the scalar bound on the
ascending branch thus requires inverting one function independent of both K
and t. The maximizing slope is the larger of this intersection slope and the
unconstrained optimum. At the latter, the derivative with respect to the
slope vanishes, so the same time derivative works across the transition.
-/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey

open Set

variable {K t u d : ℝ}

/-- Horizontal scale of the time-dependent logarithmic barrier. -/
def scale (K t : ℝ) : ℝ := K / (1 + 2 * K * t)

/-- The height of the scalar constraint in units of the horizontal scale. -/
def level (K t : ℝ) : ℝ := -3 * (1 + 2 * K * t) / (1 + 4 * K * t)

/-- Height at a point of prescribed slope on the normalized logarithmic barrier. -/
def height (s : ℝ) : ℝ := Real.exp (s + 2) * (s - 1)

/-- Inverse height on the strictly increasing branch. -/
def slope (b : ℝ) : ℝ := Function.invFunOn height (Ioi 0) b

private lemma height_deriv (s : ℝ) :
    HasDerivAt height (Real.exp (s + 2) * s) s := by
  exact (((hasDerivAt_id' s).add_const 2).exp.mul
    ((hasDerivAt_id' s).sub_const 1)).congr_deriv (by ring)

private lemma height_strictMonoOn : StrictMonoOn height (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x _ =>
    (height_deriv x).continuousAt.continuousWithinAt)
  intro s hs
  rw [(height_deriv s).deriv]
  exact mul_pos (Real.exp_pos _) (interior_subset hs)

private lemma height_surjOn : SurjOn height (Ioi 0) (Ioo (-Real.exp 2) 0) := by
  have h := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
    (f := height) (fun x _ => (height_deriv x).continuousAt.continuousWithinAt)
  have h0 : height 0 = -Real.exp 2 := by simp [height]
  have h1 : height 1 = 0 := by simp [height]
  rw [h0, h1] at h
  exact fun _ hb => image_mono Ioo_subset_Ioi_self (h hb)

private lemma level_mem (hK : 0 < K) (ht : 0 ≤ t) :
    level K t ∈ Ioo (-Real.exp 2) 0 := by
  have he : 3 < Real.exp 2 := by linarith [Real.add_one_lt_exp (x := 2) (by norm_num)]
  have hden : 0 < 1 + 4 * K * t := by positivity
  unfold level
  refine ⟨lt_of_lt_of_le (neg_lt_neg he) ((le_div_iff₀ hden).2 ?_), ?_⟩
  · nlinarith [mul_nonneg hK.le ht]
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) hden

lemma slope_pos (hK : 0 < K) (ht : 0 ≤ t) : 0 < slope (level K t) :=
  height_surjOn.mapsTo_invFunOn (level_mem hK ht)

lemma height_slope (hK : 0 < K) (ht : 0 ≤ t) :
    height (slope (level K t)) = level K t :=
  height_surjOn.rightInvOn_invFunOn (level_mem hK ht)

private lemma slope_deriv {b : ℝ} (hb : b ∈ Ioo (-Real.exp 2) 0) :
    HasDerivAt slope (Real.exp (slope b + 2) * slope b)⁻¹ b := by
  have hs : slope b ∈ Ioi 0 := height_surjOn.mapsTo_invFunOn hb
  have he : height (slope b) = b := height_surjOn.rightInvOn_invFunOn hb
  have hd : deriv height (slope b) ≠ 0 := by
    rw [(height_deriv _).deriv]
    exact (mul_pos (Real.exp_pos _) hs).ne'
  have h := Real.hasDerivAt_inverse_of_injOn height slope _ _ (slope b)
    height_strictMonoOn.injOn isOpen_Ioi (convex_Ioi _) hs
    (fun x _ => (height_deriv x).differentiableAt.differentiableWithinAt)
    hd isOpen_Ioo (he.symm ▸ hb) height_surjOn.mapsTo_invFunOn
    (fun _ hx _ => height_strictMonoOn.injOn.leftInvOn_invFunOn hx)
    height_surjOn.rightInvOn_invFunOn
  rwa [he, (height_deriv _).deriv] at h

private lemma scale_deriv (hK : 0 < K) (ht : 0 ≤ t) :
    HasDerivAt (scale K) (-2 * K ^ 2 / (1 + 2 * K * t) ^ 2) t := by
  exact ((hasDerivAt_const t K).div (((hasDerivAt_id' t).const_mul (2 * K)).const_add 1)
    (by dsimp; positivity)).congr_deriv (by ring)

private lemma level_deriv (hK : 0 < K) (ht : 0 ≤ t) :
    HasDerivAt (level K) (6 * K / (1 + 4 * K * t) ^ 2) t := by
  exact (((((hasDerivAt_id' t).const_mul (2 * K)).const_add 1).const_mul (-3)).div
    (((hasDerivAt_id' t).const_mul (4 * K)).const_add 1)
    (by dsimp; positivity)).congr_deriv (by ring)

/-- Optimal slope for the functional u times height plus d times abscissa. -/
def optimalSlope (K t u d : ℝ) : ℝ := max (slope (level K t)) (-d / u)

/-- Maximizing abscissa for a functional with negative vertical coefficient. -/
def maximizer (K t u d : ℝ) : ℝ := scale K t * Real.exp (optimalSlope K t u d + 2)

/-- The support value for a functional with u < 0 and d ≥ 0. -/
def dual (K t u d : ℝ) : ℝ :=
  let s := optimalSlope K t u d
  scale K t * (Real.exp (s + 2) * ((s - 1) * u + d))

/-- Time derivative of the support value, including the switching slope. -/
def dualDeriv (K t u d : ℝ) : ℝ :=
  let r := slope (level K t)
  let s := optimalSlope K t u d
  (-2) * K ^ 2 / (1 + 2 * K * t) ^ 2 * (Real.exp (s + 2) * ((s - 1) * u + d)) +
    scale K t * (Real.exp (s + 2) * (s * u + d) *
      ((Real.exp (r + 2) * r)⁻¹ * (6 * K / (1 + 4 * K * t) ^ 2)))

private lemma gain_deriv (hu : u < 0) (d x : ℝ) :
    HasDerivAt (fun y => let s := max y (-d / u)
      Real.exp (s + 2) * ((s - 1) * u + d))
      (Real.exp (max x (-d / u) + 2) * (max x (-d / u) * u + d)) x := by
  let s := max x (-d / u)
  have h : HasDerivAt (fun y => Real.exp (y + 2) * ((y - 1) * u + d))
      (Real.exp (s + 2) * (s * u + d)) s :=
    (((hasDerivAt_id' s).add_const 2).exp.mul
      ((((hasDerivAt_id' s).sub_const 1).mul_const u).add_const d)).congr_deriv (by ring)
  refine HasDerivAt.comp_max_const (x := x) (a := -d / u) h ?_
  intro hx
  simp [s, max_eq_right hx, div_mul_cancel₀ _ hu.ne]

theorem dual_hasDerivAt (hK : 0 < K) (ht : 0 ≤ t) (hu : u < 0) (d : ℝ) :
    HasDerivAt (fun r => dual K r u d) (dualDeriv K t u d) t := by
  have h := (slope_deriv (level_mem hK ht)).comp t (level_deriv hK ht)
  exact (scale_deriv hK ht).mul ((gain_deriv hu d _).comp t h)

lemma scale_pos (hK : 0 < K) (ht : 0 ≤ t) : 0 < scale K t := by
  unfold scale
  positivity

lemma scale_mul_level (hK : 0 < K) (ht : 0 ≤ t) :
    scale K t * level K t = scalarSectionalLowerBarrier3 K t := by
  have h : 0 < 1 + 2 * K * t := by positivity
  unfold scale level scalarSectionalLowerBarrier3
  field_simp

lemma optimalSlope_pos (hK : 0 < K) (ht : 0 ≤ t) (u d : ℝ) :
    0 < optimalSlope K t u d :=
  lt_of_lt_of_le (slope_pos hK ht) (le_max_left _ _)

/-- The maximizing abscissa admits an extremal ordered triple of sectional curvatures. -/
theorem maximizer_feasible (hK : 0 < K) (ht : 0 ≤ t) (u d : ℝ) :
    K / (1 + 4 * K * t) ≤ maximizer K t u d := by
  have hs := optimalSlope_pos hK ht u d
  refine le_trans (b := scale K t) ?_
    (le_mul_of_one_le_right (scale_pos hK ht).le (Real.one_le_exp (by positivity)))
  exact div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith [mul_nonneg hK.le ht])

private lemma barrier_at_slope (hK : 0 < K) (ht : 0 ≤ t) (s : ℝ) :
    hamiltonIveyBarrier K t (scale K t * Real.exp (s + 2)) = scale K t * height s := by
  unfold scale height
  rw [div_mul_eq_mul_div, ← hamiltonIveyTangentLine_eq_barrier_at_tangent_point hK ht]
  unfold hamiltonIveyTangentLine
  ring

theorem dual_attained (hK : 0 < K) (ht : 0 ≤ t) (u d : ℝ) :
    hamiltonIveyConvexBarrier K t (maximizer K t u d) * u + maximizer K t u d * d =
      dual K t u d := by
  have hh := height_strictMonoOn.monotoneOn (slope_pos hK ht)
    (optimalSlope_pos hK ht u d) (le_max_left _ _)
  rw [height_slope hK ht] at hh
  unfold hamiltonIveyConvexBarrier maximizer
  rw [barrier_at_slope hK ht, ← scale_mul_level hK ht,
    max_eq_right (mul_le_mul_of_nonneg_left hh (scale_pos hK ht).le)]
  unfold dual height
  ring

/-- The scalar constraint controls abscissas left of the corner. Elsewhere
the tangent line at the maximizing slope bounds the objective. -/
theorem le_dual (hK : 0 < K) (ht : 0 ≤ t) (hu : u < 0) (hd : 0 ≤ d)
    {X : ℝ} (hX : 0 ≤ X) :
    hamiltonIveyConvexBarrier K t X * u + X * d ≤ dual K t u d := by
  let s := optimalSlope K t u d
  let M := maximizer K t u d
  by_cases h : X ≤ M ∧ -d / u ≤ slope (level K t)
  · have hs : s = slope (level K t) := max_eq_left h.2
    have he : dual K t u d = scalarSectionalLowerBarrier3 K t * u + M * d := by
      rw [← dual_attained hK ht]
      have he : hamiltonIveyBarrier K t M = scalarSectionalLowerBarrier3 K t := by
        change hamiltonIveyBarrier K t (scale K t * Real.exp (s + 2)) = _
        rw [barrier_at_slope hK ht, hs, height_slope hK ht, scale_mul_level hK ht]
      change max _ (hamiltonIveyBarrier K t M) * u + M * d = _
      rw [he, max_self]
    rw [he]
    exact add_le_add (mul_le_mul_of_nonpos_right
      (scalarSectionalLowerBarrier3_le_hamiltonIveyConvexBarrier K t X) hu.le)
      (mul_le_mul_of_nonneg_right h.1 hd)
  have htang : s * X - M ≤ hamiltonIveyConvexBarrier K t X := by
    have hM : M = K * Real.exp (s + 2) / (1 + 2 * K * t) := div_mul_eq_mul_div _ _ _
    rw [hM]
    exact hamiltonIveyTangentLine_le_hamiltonIveyConvexBarrier hK ht hX
  have hstep : (s * u + d) * (X - M) ≤ 0 := by
    rcases le_total (slope (level K t)) (-d / u) with ha | ha
    · have hs : s = -d / u := max_eq_right ha
      simp [hs, div_mul_cancel₀ _ hu.ne]
    · have hs : -d / u ≤ s := le_max_right _ _
      have hneg := mul_le_mul_of_nonpos_right hs hu.le
      rw [div_mul_cancel₀ _ hu.ne] at hneg
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (sub_nonneg.mpr (le_of_not_ge fun hx => h ⟨hx, ha⟩))
  have hform : dual K t u d = M * ((s - 1) * u + d) := (mul_assoc _ _ _).symm
  rw [hform]
  linarith only [mul_le_mul_of_nonpos_right htang hu.le, hstep]

theorem dual_isGreatest (hK : 0 < K) (ht : 0 ≤ t) (hu : u < 0) (hd : 0 ≤ d) :
    IsGreatest {y | ∃ X, 0 ≤ X ∧ y = hamiltonIveyConvexBarrier K t X * u + X * d}
      (dual K t u d) := by
  refine ⟨⟨_, le_trans (by positivity) (maximizer_feasible hK ht u d),
    (dual_attained hK ht u d).symm⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact le_dual hK ht hu hd hX

end DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey
