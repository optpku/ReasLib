/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-08-20: made coefficient nonnegativity explicit
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.InverseEnergy

/-!
# Supersolutions Inverse One-Step Estimates

This module contains the one-step inverse reverse-Holder estimate used in the
first stage of weak Harnack.
-/

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

/-- One-step Sobolev gain for positive supersolutions, inverse-power case.

For `p > 0` and `0 < r < s ≤ 1`, if `u > 0` is a supersolution on `B₁`, then
```
‖u⁻¹‖_{L^{pχ}(Bᵣ)} ≤ C^{1/p} (Λp²/(1+p)² + 1)^{1/p} (s-r)^{-2/p} ‖u⁻¹‖_{Lᵖ(Bₛ)}
```
The energy estimate for the reciprocal supplies the input to the common cutoff argument. -/
theorem supersolution_preMoser_inverse
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p r s : ℝ}
    (hp : 0 < p)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |(u x)⁻¹| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |(u x)⁻¹| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((CMoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (1 + p)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |(u x)⁻¹| ^ p ∂volume) ^ (1 / p) := by
  refine reverseHolder_of_cutoff_energy (f := fun x => (u x)⁻¹)
    (K := A.1.Λ * (p / (1 + p)) ^ 2 + 1) hd hp hr hrs moser_energy_anchor_le
    (add_nonneg (mul_nonneg A.1.Λ_nonneg (sq_nonneg _)) zero_le_one) ?_
  intro η C hη hn hb hdη ht
  exact superPowerCutoff_energy_bound hd A hp (hr.trans hrs) hs1 hu_pos hsuper hpInt
    hη hb hdη ht

/-- One-step inverse-power reverse-Holder estimate for positive supersolutions. -/
theorem supersolution_reverseHolder_inverse
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p r s : ℝ}
    (hp : 0 < p)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |(u x)⁻¹| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |(u x)⁻¹| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((CMoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (1 + p)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |(u x)⁻¹| ^ p ∂volume) ^ (1 / p) := by
  exact supersolution_preMoser_inverse hd A hp hr hrs hs1 hu_pos hsuper hpInt



end DeGiorgi
