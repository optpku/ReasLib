/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Volume.Skewness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Raw and central moments of a linear projection of a convex body
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace PolarVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {A : Set E}

/-- A mean, standard deviation and signed third central moment representing the
raw moments, with a dimension-free bound on the third central moment. -/
theorem central_moments (hc : IsCompact A) (hv : Convex ℝ A)
    (hp : 0 < volume.real A) (h : E) :
    ∃ m s w : ℝ, 0 ≤ s ∧ |w| ≤ 27648 * s^3 ∧
      (∫ y in A, ⟪h,y⟫) = m * volume.real A ∧
      (∫ y in A, ⟪h,y⟫^2) = (s^2 + m^2) * volume.real A ∧
      (∫ y in A, ⟪h,y⟫^3) = (w + 3*m*s^2 + m^3) * volume.real A := by
  let M := volume.real A
  let m := (∫ y in A, ⟪h,y⟫) / M
  have hm : (∫ y in A, ⟪h,y⟫) = m * M := (div_mul_cancel₀ _ hp.ne').symm
  let Z := fun y : E => ⟪h,y⟫ - m
  have hz : Continuous Z := by unfold Z; fun_prop
  have ha (x y : E) : Z ((1/2:ℝ) • x + (1/2:ℝ) • y) = (Z x + Z y)/2 := by
    simp only [Z, inner_add_right, real_inner_smul_right]
    ring
  let s := Real.sqrt ((∫ y in A, (Z y)^2) / M)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have h2 : (∫ y in A, (Z y)^2) = s^2 * M := by
    have hi : 0 ≤ ∫ y in A, (Z y)^2 := integral_nonneg fun y => sq_nonneg _
    rw [show s^2 = _ from Real.sq_sqrt (div_nonneg hi hp.le), div_mul_cancel₀ _ hp.ne']
  let w := (∫ y in A, (Z y)^3) / M
  have h3 : (∫ y in A, (Z y)^3) = w * M := (div_mul_cancel₀ _ hp.ne').symm
  have hw : |w| ≤ 27648 * s^3 := by
    have hu := ConvexVolume.abs_integral_cube_le hv hc.isBounded hz ha hs h2.le
    rw [h3, abs_mul, abs_of_pos (show 0 < M from hp)] at hu
    exact le_of_mul_le_mul_right hu hp
  have hi (k : ℕ) : IntegrableOn (fun y => ⟪h,y⟫ ^ k) A volume :=
    ContinuousOn.integrableOn_compact hc (by fun_prop)
  have hi1 : IntegrableOn (fun y => ⟪h,y⟫) A volume := by simpa using hi 1
  have hi0 (c : ℝ) : IntegrableOn (fun _ => c) A volume := integrableOn_const hc.measure_lt_top.ne
  have hsq : (∫ y in A, ⟪h,y⟫^2) = (s^2 + m^2) * M := by
    have e : (fun y => Z y ^ 2) = fun y => ⟪h,y⟫^2 - (2*m) * ⟪h,y⟫ + m^2 := by
      funext y
      dsimp [Z]
      ring
    rw [e, integral_add ((hi 2).sub' (hi1.const_mul _)) (hi0 _),
      integral_sub (hi 2) (hi1.const_mul _), integral_const_mul, hm,
      setIntegral_const, smul_eq_mul] at h2
    change _ = _ * M at h2
    dsimp [M] at h2 ⊢
    linarith only [h2]
  refine ⟨m,s,w,hs,hw,hm,hsq,?_⟩
  have e : (fun y => Z y ^ 3) = fun y =>
      ⟪h,y⟫^3 - (3*m) * ⟪h,y⟫^2 + (3*m^2) * ⟪h,y⟫ - m^3 := by
    funext y
    dsimp [Z]
    ring
  have hi3 : IntegrableOn (fun y => ⟪h,y⟫^3 - (3*m) * ⟪h,y⟫^2 + (3*m^2) * ⟪h,y⟫) A volume :=
    ContinuousOn.integrableOn_compact hc (by fun_prop)
  rw [e, integral_sub hi3 (hi0 _),
    integral_add ((hi 3).sub' ((hi 2).const_mul _)) (hi1.const_mul _),
    integral_sub (hi 3) ((hi 2).const_mul _), integral_const_mul, integral_const_mul,
    hsq, hm, setIntegral_const, smul_eq_mul] at h3
  dsimp [M] at h3
  linarith only [h3]

end PolarVolume
