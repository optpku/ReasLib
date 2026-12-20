/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ResidualBound

/-!
# Cubic remainder of the low-frame center drift

The residual is the first coordinate of full center displacement minus
its prescribed quadratic drift. It vanishes at zero radius. A zero-scale
vanishing identity and a factorization away from both zero sets extend
the factorization across them. A bounded quotient then gives a uniform
remainder proportional to the absolute control scale times the cube of
the absolute radius.
-/

public section

noncomputable section

namespace DFP.TwoLeg.Mixed

/-- The prescribed quadratic coefficient of the incoming low-frame full-center displacement. -/
@[expose]
def centerDriftCoefficient (θ : ℝ × ℝ × ℝ) : ℝ :=
  -(2 * θ.1 ^ 2 * (6 * θ.2.2 - θ.2.1 + 96) / 9)

/-- The low-frame full-center residual vanishes at zero radius for every mixed
parameter triple. -/
theorem centerResidual_zeroRadius (θ : ℝ × ℝ × ℝ) :
    (observableMap θ.1 (input θ 0)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * (0 : ℝ) ^ 2 = 0 := by
  have hinput : input θ 0 = (0, 2, 1) := by
    obtain ⟨b, P, J⟩ := θ
    simp [input_apply]
  rw [hinput, observableMap_fullCenterDisplacement_zeroRadius]
  simp

/-- At zero control scale, the low-frame full-center residual vanishes at radius
`r` if the first coordinate of the raw full-center displacement vanishes at
the canonical mixed input. -/
theorem centerResidual_zeroScale_of_rawCertificate
    (θ : ℝ × ℝ × ℝ) (r : ℝ) (hθ : θ.1 = 0)
    (hraw : (observableMap 0 (input θ r)).fullCenterDisplacement 0 = 0) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 = 0 := by
  have hobs :
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 = 0 := by
    simpa [hθ] using hraw
  rw [hobs]
  simp [centerDriftCoefficient, hθ]

/-- At zero control scale, the low-frame full-center residual vanishes at radius
`r` if the first coordinate of the full-center displacement vanishes at
the reduced base shape `(r, 2, 1)` with zero control. -/
theorem centerResidual_zeroScale_of_baseShapeCertificate
    (θ : ℝ × ℝ × ℝ) (r : ℝ) (hθ : θ.1 = 0)
    (hbase : (observableMap 0 (r, 2, 1)).fullCenterDisplacement 0 = 0) :
    (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 = 0 := by
  apply centerResidual_zeroScale_of_rawCertificate θ r hθ
  rw [input_eq_baseShape_of_zeroScale θ r hθ]
  exact hbase

/-- If the low-frame full-center residual vanishes at zero scale and at zero radius,
a cubic factorization with quotient `Q` where both are nonzero extends to all
mixed parameter triples and radii. -/
theorem centerResidual_cubicFactorization_of_branches
    {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hscale : ∀ θ r, θ.1 = 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 = 0)
    (hradius : ∀ θ,
      (observableMap θ.1 (input θ 0)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * (0 : ℝ) ^ 2 = 0)
    (hpunctured : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 =
      (θ.1 * r ^ (3 : ℕ)) • Q θ r) :
    ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 =
        (θ.1 * r ^ (3 : ℕ)) • Q θ r := by
  intro θ r
  by_cases hθ : θ.1 = 0
  · rw [hscale θ r hθ, hθ]
    simp
  · by_cases hr : r = 0
    · subst r
      rw [hradius θ]
      simp
    · exact hpunctured θ r hθ hr

/-- The low-frame full-center residual factors cubically with quotient `Q` at every
mixed parameter triple and radius if it vanishes at zero scale and has that
factorization where both scale and radius are nonzero. The unconditional
zero-radius identity supplies the remaining branch. -/
theorem centerResidual_cubicFactorization_of_zeroScale_and_punctured
    {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hscale : ∀ θ r, θ.1 = 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 = 0)
    (hpunctured : ∀ θ r, θ.1 ≠ 0 → r ≠ 0 →
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2 =
      (θ.1 * r ^ (3 : ℕ)) • Q θ r) :
    ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 =
        (θ.1 * r ^ (3 : ℕ)) • Q θ r := by
  exact centerResidual_cubicFactorization_of_branches hscale
    (fun θ ↦ centerResidual_zeroRadius θ) hpunctured

/-- An exact cubic factorization of the low-frame full-center residual and a quotient
uniformly bounded on `θ ∈ K` for sufficiently small `|r|` give a uniform bound of the
form `C * |θ.1| * |r| ^ (3 : ℝ)` for the residual norm. -/
theorem centerResidual_uniformBound_of_cubicFactorization
    {K : Set (ℝ × ℝ × ℝ)}
    {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hfactor : ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 =
        (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hQ : ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) := by
  exact norm_le_of_cubic_residual_factorization hfactor hQ

/-- If the low-frame full-center residual equals a normal-form residual pointwise,
then a cubic factorization of the normal form also factors the full-center residual. -/
theorem centerResidual_factorization_of_normalForm
    {N Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hmap : ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 = N θ r)
    (hfactor : ∀ θ r, N θ r = (θ.1 * r ^ (3 : ℕ)) • Q θ r) :
    ∀ θ r,
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ 2 =
        (θ.1 * r ^ (3 : ℕ)) • Q θ r := by
  intro θ r
  rw [hmap, hfactor]

open Filter
open scoped Topology

/-- The low-frame full-center displacement minus its quadratic drift term has a
weighted cubic big-O bound if it eventually agrees on `principal K ×ˢ 𝓝 0` with a
normal form that factors as `(θ.1 * r ^ 3) • Q θ r` with uniformly bounded quotient
on `K` near radius zero. -/
theorem centerResidual_isBigOWith_of_normalForm
    {K : Set (ℝ × ℝ × ℝ)}
    {N Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hmap :
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        (observableMap z.1.1 (input z.1 z.2)).fullCenterDisplacement 0 -
          centerDriftCoefficient z.1 * z.2 ^ 2) =ᶠ[
        principal K ×ˢ 𝓝 0]
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ N z.1 z.2))
    (hfactor : ∀ θ r, N θ r = (θ.1 * r ^ (3 : ℕ)) • Q θ r)
    (hQ : ∃ C > 0, ∃ δ > 0, ∀ θ ∈ K, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C) :
    ∃ C > 0,
      Asymptotics.IsBigOWith C
        (principal K ×ˢ 𝓝 0)
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (observableMap z.1.1 (input z.1 z.2)).fullCenterDisplacement 0 -
            centerDriftCoefficient z.1 * z.2 ^ 2)
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ |z.1.1| * |z.2| ^ (3 : ℝ)) := by
  exact isBigOWith_of_eventuallyEq_cubic_residual_factorization
    (R := fun θ r ↦
      (observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ 2)
    hmap hfactor hQ

end DFP.TwoLeg.Mixed
