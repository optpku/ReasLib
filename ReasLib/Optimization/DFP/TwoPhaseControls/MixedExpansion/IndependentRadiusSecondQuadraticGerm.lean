/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondOrderJet
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondOrderJet
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet

public section

noncomputable section

namespace DFP.TwoLeg.Mixed

/-!
The independent-radius factor and residual germs supply coefficients for the
physical-drift amplitude remainder. The low-gradient chart calculation in
`IndependentRadiusSecondOrderJet` transfers those coefficients to the normalized
second gradient.
-/

/-- If the radius, metric and gradient paths have the stated second-leg component
germs and the chart agrees pointwise with the normalized low gradient, the
low-gradient germ has zero linear coefficient and quadratic coefficient
equal to the gradient-Q quadratic coefficient minus 2. -/
theorem independentRadiusSecondGradientLow_explicitCertificates
    (θ : ℝ × ℝ × ℝ)
    {radius metricA metricC metricD gradientQ gradientU : ℝ → ℝ}
    (hradius : HasQuadraticGerm radius 0 1 0)
    (hmetricA : HasQuadraticGerm metricA 0 0 6)
    (hmetricC : HasQuadraticGerm metricC 0 2
      (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3))
    (hmetricD : HasQuadraticGerm metricD 1 (8 * θ.1)
      (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
        78 * θ.1 ^ 2 - 3) / 3))
    (hgradientQ : HasQuadraticGerm gradientQ 1 0
      ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
        384 * θ.1 ^ 2 - 81) / 18))
    (hgradientU : HasQuadraticGerm gradientU 0
      (-θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9)
      (-(3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 288 * θ.2.2 * θ.1 ^ 2 -
        θ.2.1 ^ 2 * θ.1 ^ 2 + 48 * θ.2.1 * θ.1 ^ 2 +
        1314 * θ.1 ^ 2 - 162) / 27))
    (hpath : ∀ r : ℝ,
      lowGradientChartPath radius metricA metricC metricD gradientQ gradientU r =
        (independentRadiusSecondGradient (θ, r)).1) :
    HasQuadraticGerm
      (fun r ↦ (independentRadiusSecondGradient (θ, r)).1)
      1 0 ((θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18) := by
  have hcertificate :=
    independentRadiusSecondGradientLow_quadraticGerm_of_chartFactorization θ
      hradius hmetricA hmetricC hmetricD hgradientQ hgradientU hpath
  have hconstant : (1 : ℝ) = 1 := rfl
  have hlinear : (0 : ℝ) = 0 := rfl
  have hquadratic :
      (24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
        384 * θ.1 ^ 2 - 81) / 18 - (2 : ℝ) ^ 2 / 2 =
        (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18 := by
    ring
  exact hcertificate.congrCoefficients hconstant hlinear hquadratic

/-- The low and high normalized spectral factors and the low and high normalized
gradient factors of the first leg have the stated quadratic germs at zero
along the independent-radius path. -/
theorem independentRadiusFirstFactorQuadraticGerms (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
        (fun r ↦ (independentRadiusFirstSpectral (θ, r)).1)
        2 (θ.1 * (2 * θ.2.2 + θ.2.1 + 4))
          (θ.2.1 * θ.2.2 * θ.1 ^ 2 + 4 * θ.2.2 * θ.1 ^ 2 +
            2 * θ.2.1 * θ.1 ^ 2 - 10 * θ.1 ^ 2 + 2) ∧
      HasQuadraticGerm
        (fun r ↦ (independentRadiusFirstSpectral (θ, r)).2)
        1 (-2 * θ.1) (6 * θ.1 ^ 2) ∧
      HasQuadraticGerm
        (fun r ↦ (independentRadiusFirstGradient (θ, r)).1)
        1 (-2 * θ.1)
          (-2 * θ.2.1 * θ.1 ^ 2 / 3 + 4 * θ.1 ^ 2 - 5 / 2) ∧
      HasQuadraticGerm
        (fun r ↦ (independentRadiusFirstGradient (θ, r)).2)
        1 (θ.1 * (θ.2.1 - 6) / 3)
          (-2 * θ.2.2 * θ.1 ^ 2 - θ.2.1 * θ.1 ^ 2 - 1 / 2) := by
  let b : ℝ := θ.1
  let P : ℝ := θ.2.1
  let J : ℝ := θ.2.2
  let X : ℝ → ℝ := fun r ↦ r
  let A : ℝ → ℝ := fun r ↦ (independentRadiusFirstResiduals (θ, r)).1
  let C : ℝ → ℝ := fun r ↦ (independentRadiusFirstResiduals (θ, r)).2.1
  let D : ℝ → ℝ := fun r ↦ (independentRadiusFirstResiduals (θ, r)).2.2
  let q : ℝ → ℝ := fun r ↦ (independentRadiusFirstGradientResiduals (θ, r)).1
  let u : ℝ → ℝ := fun r ↦ (independentRadiusFirstGradientResiduals (θ, r)).2
  obtain ⟨hA, hC, hD, hq, hu⟩ := independentFirstResidualQuadraticGerms b P J
  have hA' : HasQuadraticGerm A 3 (b * (2 * J + P - 2))
      (J * P * b ^ 2 - 1) := by
    apply hA.congrFunction
    intro r
    simp [A, b, P, J, independentRadiusFirstResiduals]
  have hC' : HasQuadraticGerm C 1 (-4 * b)
      (-2 * J * b ^ 2 - P * b ^ 2 + 6 * b ^ 2 - 3) := by
    apply hC.congrFunction
    intro r
    simp [C, b, P, J, independentRadiusFirstResiduals]
  have hD' : HasQuadraticGerm D 1 (-2 * b) (6 * b ^ 2 - 1) := by
    apply hD.congrFunction
    intro r
    simp [D, b, P, J, independentRadiusFirstResiduals]
  have hq' : HasQuadraticGerm q 1 (-2 * b)
      (-2 * P * b ^ 2 / 3 + 4 * b ^ 2 - 2) := by
    apply hq.congrFunction
    intro r
    simp [q, b, P, independentRadiusFirstGradientResiduals]
  have hu' : HasQuadraticGerm u 0 (b * (P + 6) / 3)
      (2 * P * b ^ 2 / 3 - 4 * b ^ 2 + 2) := by
    apply hu.congrFunction
    intro r
    simp [u, b, P, independentRadiusFirstGradientResiduals]
  have hX : HasQuadraticGerm X 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp [X, quadraticModel]
  let mA : ℝ → ℝ := fun r ↦ X r ^ 2 * A r
  let mC : ℝ → ℝ := fun r ↦ X r * C r
  let mD : ℝ → ℝ := D
  have hmAraw := (hX.mul hX).mul hA'
  have hmApath : ∀ r : ℝ, mA r = X r * X r * A r := by
    intro r
    simp [mA, pow_two]
  have hmAcoeff := hmAraw.congrFunction hmApath
  have hmA : HasQuadraticGerm mA 0 0 3 := by
    apply hmAcoeff.congrCoefficients
    · ring
    · ring
    · ring
  have hmCraw := hX.mul hC'
  have hmCpath : ∀ r : ℝ, mC r = X r * C r := by
    intro r
    rfl
  have hmCcoeff := hmCraw.congrFunction hmCpath
  have hmC : HasQuadraticGerm mC 0 1 (-4 * b) := by
    apply hmCcoeff.congrCoefficients
    · ring
    · ring
    · ring
  have hmD : HasQuadraticGerm mD 1 (-2 * b) (6 * b ^ 2 - 1) := by
    simpa only [mD] using hD'
  let rad : ℝ → ℝ := fun r ↦ (mA r - mD r) ^ 2 + 4 * (mC r) ^ 2
  have hradRaw := ((hmA.sub hmD).mul (hmA.sub hmD)).add
    ((hmC.mul hmC).constMul 4)
  have hradPath : ∀ r : ℝ,
      rad r = (mA r - mD r) * (mA r - mD r) + 4 * (mC r * mC r) := by
    intro r
    simp [rad, pow_two]
  have hradCoeff := hradRaw.congrFunction hradPath
  have hrad : HasQuadraticGerm rad 1 (-4 * b) (16 * b ^ 2 - 4) := by
    apply hradCoeff.congrCoefficients
    · ring
    · ring
    · ring
  let gap : ℝ → ℝ := fun r ↦ Real.sqrt (rad r)
  have hgapRaw := hrad.sqrtOne
  have hgapPath : ∀ r : ℝ, gap r = Real.sqrt (rad r) := by
    intro r
    rfl
  have hgapCoeff := hgapRaw.congrFunction hgapPath
  have hgap : HasQuadraticGerm gap 1 (-2 * b) (2 * (3 * b ^ 2 - 1)) := by
    apply hgapCoeff.congrCoefficients
    · ring
    · ring
    · ring
  let high : ℝ → ℝ := fun r ↦ (mA r + mD r + gap r) / 2
  let low : ℝ → ℝ := fun r ↦ (mA r + mD r - gap r) / 2
  have hhighRaw := ((hmA.add hmD).add hgap).constMul (1 / 2 : ℝ)
  have hhighPath : ∀ r : ℝ,
      high r = (1 / 2 : ℝ) * (mA r + mD r + gap r) := by
    intro r
    simp [high]
    ring
  have hhighCoeff := hhighRaw.congrFunction hhighPath
  have hhigh : HasQuadraticGerm high 1 (-2 * b) (6 * b ^ 2) := by
    apply hhighCoeff.congrCoefficients
    · ring
    · ring
    · ring
  have hlowRaw := ((hmA.add hmD).sub hgap).constMul (1 / 2 : ℝ)
  have hlowPath : ∀ r : ℝ,
      low r = (1 / 2 : ℝ) * (mA r + mD r - gap r) := by
    intro r
    simp [low]
    ring
  have hlowCoeff := hlowRaw.congrFunction hlowPath
  have hlow : HasQuadraticGerm low 0 0 2 := by
    apply hlowCoeff.congrCoefficients
    · ring
    · ring
    · ring
  let numeratorSpectral : ℝ → ℝ := fun r ↦ A r * D r - C r ^ 2
  have hnumRaw := (hA'.mul hD').sub (hC'.mul hC')
  have hnumPath : ∀ r : ℝ,
      numeratorSpectral r = A r * D r - C r * C r := by
    intro r
    dsimp [numeratorSpectral]
    ring
  have hnumCoeff := hnumRaw.congrFunction hnumPath
  have hnum : HasQuadraticGerm numeratorSpectral 2
      (b * (2 * J + P))
      (J * P * b ^ 2 - 6 * b ^ 2 + 2) := by
    apply hnumCoeff.congrCoefficients
    · ring
    · ring
    · ring
  have hbase : (1 : ℝ) ≠ 0 := by
    norm_num
  have hLraw := hnum.div hhigh hbase
  have hL : HasQuadraticGerm
      (fun r ↦ numeratorSpectral r / high r) 2
      (b * (2 * J + P + 4))
      (J * P * b ^ 2 + 4 * J * b ^ 2 + 2 * P * b ^ 2 -
        10 * b ^ 2 + 2) := by
    apply hLraw.congrCoefficients
    · ring
    · ring
    · ring
  let denomRad : ℝ → ℝ := fun r ↦ (mD r - low r) ^ 2 + (mC r) ^ 2
  have hdenomRadRaw := ((hmD.sub hlow).mul (hmD.sub hlow)).add (hmC.mul hmC)
  have hdenomRadPath : ∀ r : ℝ,
      denomRad r = (mD r - low r) * (mD r - low r) + mC r * mC r := by
    intro r
    simp [denomRad, pow_two]
  have hdenomRadCoeff := hdenomRadRaw.congrFunction hdenomRadPath
  have hdenomRad : HasQuadraticGerm denomRad 1 (-4 * b) (16 * b ^ 2 - 5) := by
    apply hdenomRadCoeff.congrCoefficients
    · ring
    · ring
    · ring
  let denom : ℝ → ℝ := fun r ↦ Real.sqrt (denomRad r)
  have hdenomRaw := hdenomRad.sqrtOne
  have hdenomPath : ∀ r : ℝ, denom r = Real.sqrt (denomRad r) := by
    intro r
    rfl
  have hdenomCoeff := hdenomRaw.congrFunction hdenomPath
  have hdenom : HasQuadraticGerm denom 1 (-2 * b) (6 * b ^ 2 - 5 / 2) := by
    apply hdenomCoeff.congrCoefficients
    · ring
    · ring
    · ring
  let numeratorLow : ℝ → ℝ := fun r ↦
    (mD r - low r) * q r - X r ^ 2 * C r * u r
  have hnumLowRaw := ((hmD.sub hlow).mul hq').sub
    (((hX.mul hX).mul hC').mul hu')
  have hnumLowPath : ∀ r : ℝ,
      numeratorLow r = (mD r - low r) * q r -
        (X r * X r) * C r * u r := by
    intro r
    simp [numeratorLow, pow_two]
  have hnumLowCoeff := hnumLowRaw.congrFunction hnumLowPath
  have hnumLow : HasQuadraticGerm numeratorLow 1 (-4 * b)
      (-2 * P * b ^ 2 / 3 + 14 * b ^ 2 - 5) := by
    apply hnumLowCoeff.congrCoefficients
    · ring
    · ring
    · ring
  let numeratorHigh : ℝ → ℝ := fun r ↦
    C r * q r + (mD r - low r) * u r
  have hnumHighRaw := (hC'.mul hq').add ((hmD.sub hlow).mul hu')
  have hnumHighPath : ∀ r : ℝ,
      numeratorHigh r = C r * q r + (mD r - low r) * u r := by
    intro r
    rfl
  have hnumHighCoeff := hnumHighRaw.congrFunction hnumHighPath
  have hnumHigh : HasQuadraticGerm numeratorHigh 1
      (b * (P - 12) / 3)
      (-2 * J * b ^ 2 - 5 * P * b ^ 2 / 3 + 10 * b ^ 2 - 3) := by
    apply hnumHighCoeff.congrCoefficients
    · ring
    · ring
    · ring
  have hQraw := hnumLow.div hdenom hbase
  have hQ : HasQuadraticGerm
      (fun r ↦ numeratorLow r / denom r) 1 (-2 * b)
      (-2 * P * b ^ 2 / 3 + 4 * b ^ 2 - 5 / 2) := by
    apply hQraw.congrCoefficients
    · ring
    · ring
    · ring
  have hUraw := hnumHigh.div hdenom hbase
  have hU : HasQuadraticGerm
      (fun r ↦ numeratorHigh r / denom r) 1
      (b * (P - 6) / 3) (-2 * J * b ^ 2 - P * b ^ 2 - 1 / 2) := by
    apply hUraw.congrCoefficients
    · ring
    · ring
    · ring
  have hLpath : ∀ r : ℝ,
      numeratorSpectral r / high r =
        (independentRadiusFirstSpectral (θ, r)).1 := by
    intro r
    simp [independentRadiusFirstSpectral,
      independentRadiusFirstMetricTriple, independentRadiusFirstResiduals,
      RealSymmetric2.high, RealSymmetric2.gap,
      numeratorSpectral, high, gap, mA, mC, mD, rad, A, C, D, X]
    ring_nf
  have hHpath : ∀ r : ℝ,
      high r = (independentRadiusFirstSpectral (θ, r)).2 := by
    intro r
    simp [independentRadiusFirstSpectral,
      independentRadiusFirstMetricTriple, independentRadiusFirstResiduals,
      RealSymmetric2.high, RealSymmetric2.gap,
      high, gap, mA, mC, mD, rad, A, C, D, X]
    ring_nf
  have hQpath : ∀ r : ℝ,
      numeratorLow r / denom r =
        (independentRadiusFirstGradient (θ, r)).1 := by
    intro r
    simp [independentRadiusFirstGradient,
      independentRadiusFirstMetricTriple, independentRadiusFirstResiduals,
      independentRadiusFirstGradientResiduals,
      RealSymmetric2.low, RealSymmetric2.gap, RealSymmetric2.lowDenom,
      numeratorLow, denom, denomRad, low, gap, mA, mC, mD, rad, A, C, D,
      q, u, X]
    ring_nf
  have hUpath : ∀ r : ℝ,
      numeratorHigh r / denom r =
        (independentRadiusFirstGradient (θ, r)).2 := by
    intro r
    simp [independentRadiusFirstGradient,
      independentRadiusFirstMetricTriple, independentRadiusFirstResiduals,
      independentRadiusFirstGradientResiduals,
      RealSymmetric2.low, RealSymmetric2.gap, RealSymmetric2.lowDenom,
      numeratorHigh, denom, denomRad, low, gap, mA, mC, mD, rad, A, C, D,
      q, u, X]
    ring_nf
  have hLfinal := hL.congrFunction (fun r ↦ (hLpath r).symm)
  have hHfinal := hhigh.congrFunction (fun r ↦ (hHpath r).symm)
  have hQfinal := hQ.congrFunction (fun r ↦ (hQpath r).symm)
  have hUfinal := hU.congrFunction (fun r ↦ (hUpath r).symm)
  have hLout : HasQuadraticGerm
      (fun r ↦ (independentRadiusFirstSpectral (θ, r)).1)
      2 (θ.1 * (2 * θ.2.2 + θ.2.1 + 4))
        (θ.2.1 * θ.2.2 * θ.1 ^ 2 + 4 * θ.2.2 * θ.1 ^ 2 +
          2 * θ.2.1 * θ.1 ^ 2 - 10 * θ.1 ^ 2 + 2) := by
    apply hLfinal.congrCoefficients
    · rfl
    · rfl
    · dsimp [b, P, J]
      ring
  have hHout : HasQuadraticGerm
      (fun r ↦ (independentRadiusFirstSpectral (θ, r)).2)
      1 (-2 * θ.1) (6 * θ.1 ^ 2) := by
    apply hHfinal.congrCoefficients
    · rfl
    · rfl
    · rfl
  have hQout : HasQuadraticGerm
      (fun r ↦ (independentRadiusFirstGradient (θ, r)).1)
      1 (-2 * θ.1)
        (-2 * θ.2.1 * θ.1 ^ 2 / 3 + 4 * θ.1 ^ 2 - 5 / 2) := by
    apply hQfinal.congrCoefficients
    · rfl
    · rfl
    · rfl
  have hUout : HasQuadraticGerm
      (fun r ↦ (independentRadiusFirstGradient (θ, r)).2)
      1 (θ.1 * (θ.2.1 - 6) / 3)
        (-2 * θ.2.2 * θ.1 ^ 2 - θ.2.1 * θ.1 ^ 2 - 1 / 2) := by
    apply hUfinal.congrCoefficients
    · rfl
    · rfl
    · rfl
  exact ⟨hLout, hHout, hQout, hUout⟩

/-! The second-leg component germs describe algebraic transport in the normalized
chart. Identifying this chart with the raw step is a separate calculation. -/

/-- Composing the rational second-leg normal form with the first-leg factor germs
gives the stated quadratic germs at zero for the three normalized metric
residuals and the two normalized gradient residuals. -/
theorem independentRadiusSecondComponentQuadraticGerms
    (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
        (fun r ↦
          (independentSecondResiduals θ.1 r
            (independentRadiusFirstSpectral (θ, r)).1
            (independentRadiusFirstSpectral (θ, r)).2
            (independentRadiusFirstGradient (θ, r)).1
            (independentRadiusFirstGradient (θ, r)).2).1)
        6 (θ.1 * (30 * θ.2.2 + 7 * θ.2.1 + 204) / 3)
          ((12 * θ.2.2 ^ 2 * θ.1 ^ 2 + 11 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
              540 * θ.2.2 * θ.1 ^ 2 - θ.2.1 ^ 2 * θ.1 ^ 2 +
              78 * θ.2.1 * θ.1 ^ 2 + 2058 * θ.1 ^ 2 - 66) / 3) ∧
      HasQuadraticGerm
        (fun r ↦
          (independentSecondResiduals θ.1 r
            (independentRadiusFirstSpectral (θ, r)).1
            (independentRadiusFirstSpectral (θ, r)).2
            (independentRadiusFirstGradient (θ, r)).1
            (independentRadiusFirstGradient (θ, r)).2).2.1)
        2 (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3)
          ((3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 432 * θ.2.2 * θ.1 ^ 2 -
              θ.2.1 ^ 2 * θ.1 ^ 2 + 72 * θ.2.1 * θ.1 ^ 2 +
              2538 * θ.1 ^ 2 - 126) / 9) ∧
      HasQuadraticGerm
        (fun r ↦
          (independentSecondResiduals θ.1 r
            (independentRadiusFirstSpectral (θ, r)).1
            (independentRadiusFirstSpectral (θ, r)).2
            (independentRadiusFirstGradient (θ, r)).1
            (independentRadiusFirstGradient (θ, r)).2).2.2)
        1 (8 * θ.1)
          (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
              78 * θ.1 ^ 2 - 3) / 3) ∧
      HasQuadraticGerm
        (fun r ↦
          (independentSecondGradientResiduals θ.1 r
            (independentRadiusFirstSpectral (θ, r)).1
            (independentRadiusFirstSpectral (θ, r)).2
            (independentRadiusFirstGradient (θ, r)).1
            (independentRadiusFirstGradient (θ, r)).2).1)
        1 0
          ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
              384 * θ.1 ^ 2 - 81) / 18) ∧
      HasQuadraticGerm
        (fun r ↦
          (independentSecondGradientResiduals θ.1 r
            (independentRadiusFirstSpectral (θ, r)).1
            (independentRadiusFirstSpectral (θ, r)).2
            (independentRadiusFirstGradient (θ, r)).1
            (independentRadiusFirstGradient (θ, r)).2).2)
        0 (-θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9)
          (-(3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 288 * θ.2.2 * θ.1 ^ 2 -
              θ.2.1 ^ 2 * θ.1 ^ 2 + 48 * θ.2.1 * θ.1 ^ 2 +
              1314 * θ.1 ^ 2 - 162) / 27) := by
  let b : ℝ := θ.1
  let P : ℝ := θ.2.1
  let J : ℝ := θ.2.2
  let X : ℝ → ℝ := fun r ↦ r
  let L : ℝ → ℝ := fun r ↦ (independentRadiusFirstSpectral (θ, r)).1
  let H : ℝ → ℝ := fun r ↦ (independentRadiusFirstSpectral (θ, r)).2
  let Q : ℝ → ℝ := fun r ↦ (independentRadiusFirstGradient (θ, r)).1
  let U : ℝ → ℝ := fun r ↦ (independentRadiusFirstGradient (θ, r)).2
  obtain ⟨hL0, hH0, hQ0, hU0⟩ := independentRadiusFirstFactorQuadraticGerms θ
  have hL : HasQuadraticGerm L 2 (b * (2 * J + P + 4))
      (J * P * b ^ 2 + 4 * J * b ^ 2 + 2 * P * b ^ 2 -
        10 * b ^ 2 + 2) := by
    apply hL0.congrCoefficients
    · rfl
    · rfl
    · dsimp [b, P, J]
      ring
  have hH : HasQuadraticGerm H 1 (-2 * b) (6 * b ^ 2) := by
    simpa only [H, b, P, J] using hH0
  have hQ : HasQuadraticGerm Q 1 (-2 * b)
      (-2 * P * b ^ 2 / 3 + 4 * b ^ 2 - 5 / 2) := by
    simpa only [Q, b, P, J] using hQ0
  have hU : HasQuadraticGerm U 1 (b * (P - 6) / 3)
      (-2 * J * b ^ 2 - P * b ^ 2 - 1 / 2) := by
    simpa only [U, b, P, J] using hU0
  have hX : HasQuadraticGerm X 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp [X, quadraticModel]
  let K : ℝ → ℝ := fun _ ↦ 2 * b
  have hK : HasQuadraticGerm K (2 * b) 0 0 := by
    apply (HasQuadraticGerm.model (2 * b) 0 0).congrFunction
    intro r
    simp [K, quadraticModel]
  have hXLQRaw := (hX.mul hL).mul hQ
  have hHUraw := hH.mul hU
  let w₁ : ℝ → ℝ := fun r ↦ X r * L r * Q r - K r * H r * U r
  let w₂ : ℝ → ℝ := fun r ↦ H r * U r - K r * X r * L r * Q r
  have hKHUraw := (hK.mul hH).mul hU
  have hw₁raw := hXLQRaw.sub hKHUraw
  have hw₁path : ∀ r : ℝ,
      w₁ r = X r * L r * Q r - K r * H r * U r := by
    intro r
    rfl
  have hw₁ := hw₁raw.congrFunction hw₁path
  have hKXLQraw := (hK.mul hXLQRaw)
  have hw₂raw := hHUraw.sub hKXLQraw
  have hw₂path : ∀ r : ℝ,
      w₂ r = H r * U r - K r * (X r * L r * Q r) := by
    intro r
    ring
  have hw₂ := hw₂raw.congrFunction hw₂path
  let β : ℝ → ℝ := fun r ↦ X r * L r * Q r * w₁ r + H r * U r * w₂ r
  let γ : ℝ → ℝ := fun r ↦ X r ^ 2 * L r * w₁ r ^ 2 + H r * w₂ r ^ 2
  have hβraw := hXLQRaw.mul hw₁ |>.add (hHUraw.mul hw₂)
  have hβpath : ∀ r : ℝ,
      β r = (X r * L r * Q r) * w₁ r + (H r * U r) * w₂ r := by
    intro r
    rfl
  have hβ := hβraw.congrFunction hβpath
  have hγraw := ((hX.mul hX).mul hL).mul (hw₁.mul hw₁) |>.add (hH.mul (hw₂.mul hw₂))
  have hγpath : ∀ r : ℝ,
      γ r = (X r * X r * L r) * (w₁ r * w₁ r) +
        H r * (w₂ r * w₂ r) := by
    intro r
    simp [γ, pow_two]
  have hγ := hγraw.congrFunction hγpath
  have hβbase :
      0 * 2 * 1 * (0 * 2 * 1 - 2 * b * 1 * 1) +
          1 * 1 * (1 * 1 - 2 * b * (0 * 2 * 1)) ≠ 0 := by
    norm_num
  have hγbase :
      0 * 0 * 2 * ((0 * 2 * 1 - 2 * b * 1 * 1) *
          (0 * 2 * 1 - 2 * b * 1 * 1)) +
          1 * ((1 * 1 - 2 * b * (0 * 2 * 1)) *
            (1 * 1 - 2 * b * (0 * 2 * 1))) ≠ 0 := by
    norm_num
  let A : ℝ → ℝ := fun r ↦
    L r - X r ^ 2 * L r ^ 2 * w₁ r ^ 2 / γ r + L r ^ 2 * Q r ^ 2 / β r
  let C : ℝ → ℝ := fun r ↦
    -(X r * L r * H r * w₁ r * w₂ r) / γ r +
      L r * Q r * H r * U r / β r
  let D : ℝ → ℝ := fun r ↦
    H r - H r ^ 2 * w₂ r ^ 2 / γ r + H r ^ 2 * U r ^ 2 / β r
  have htermAγ := (((hX.mul hX).mul (hL.mul hL)).mul (hw₁.mul hw₁)).div hγ hγbase
  have htermAβ := ((hL.mul hL).mul (hQ.mul hQ)).div hβ hβbase
  have hAraw := (hL.sub htermAγ).add htermAβ
  have hApath : ∀ r : ℝ,
      A r = L r - X r * X r * (L r * L r) * (w₁ r * w₁ r) / γ r +
        (L r * L r) * (Q r * Q r) / β r := by
    intro r
    simp [A, pow_two]
  have hAraw' := hAraw.congrFunction hApath
  have hA : HasQuadraticGerm A 6
      (b * (30 * J + 7 * P + 204) / 3)
      ((12 * J ^ 2 * b ^ 2 + 11 * J * P * b ^ 2 + 540 * J * b ^ 2 -
          P ^ 2 * b ^ 2 + 78 * P * b ^ 2 + 2058 * b ^ 2 - 66) / 3) := by
    apply hAraw'.congrCoefficients
    · ring
    · ring
    · ring
  have htermCγ := (((((hX.mul hL).mul hH).mul hw₁).mul hw₂).div hγ hγbase).neg
  have htermCβ := (((hL.mul hQ).mul hH).mul hU).div hβ hβbase
  have hCraw := htermCγ.add htermCβ
  have hCpath : ∀ r : ℝ,
      C r = -(X r * L r * H r * w₁ r * w₂ r / γ r) +
        L r * Q r * H r * U r / β r := by
    intro r
    simp [C]
    ring
  have hCraw' := hCraw.congrFunction hCpath
  have hC : HasQuadraticGerm C 2
      (b * (6 * J + P + 84) / 3)
      ((3 * P * J * b ^ 2 + 432 * J * b ^ 2 - P ^ 2 * b ^ 2 +
          72 * P * b ^ 2 + 2538 * b ^ 2 - 126) / 9) := by
    apply hCraw'.congrCoefficients
    · ring
    · ring
    · ring
  have htermDγ := ((hH.mul hH).mul (hw₂.mul hw₂)).div hγ hγbase
  have htermDβ := ((hH.mul hH).mul (hU.mul hU)).div hβ hβbase
  have hDraw := (hH.sub htermDγ).add htermDβ
  have hDpath : ∀ r : ℝ,
      D r = H r - H r * H r * (w₂ r * w₂ r) / γ r +
        H r * H r * (U r * U r) / β r := by
    intro r
    simp [D, pow_two]
  have hDraw' := hDraw.congrFunction hDpath
  have hD : HasQuadraticGerm D 1 (8 * b)
      (4 * (6 * J * b ^ 2 + P * b ^ 2 + 78 * b ^ 2 - 3) / 3) := by
    apply hDraw'.congrCoefficients
    · ring
    · ring
    · ring
  let δ : ℝ → ℝ := fun r ↦ L r * Q r ^ 2 + H r * U r ^ 2
  have hδraw := (hL.mul (hQ.mul hQ)).add (hH.mul (hU.mul hU))
  have hδpath : ∀ r : ℝ,
      δ r = L r * (Q r * Q r) + H r * (U r * U r) := by
    intro r
    simp [δ, pow_two]
  have hδ := hδraw.congrFunction hδpath
  let threeβ : ℝ → ℝ := fun r ↦ 3 * β r
  have hthreeβ := hβ.constMul 3
  have hthree :
      3 * (0 * 2 * 1 * (0 * 2 * 1 - 2 * b * 1 * 1) +
        1 * 1 * (1 * 1 - 2 * b * (0 * 2 * 1))) ≠ 0 := by
    norm_num
  let q : ℝ → ℝ := fun r ↦ Q r - X r * δ r * w₁ r / threeβ r
  let u : ℝ → ℝ := fun r ↦ U r - δ r * w₂ r / threeβ r
  have hqraw := hQ.sub (((hX.mul hδ).mul hw₁).div hthreeβ hthree)
  have huRaw := hU.sub ((hδ.mul hw₂).div hthreeβ hthree)
  have hqpath : ∀ r : ℝ,
      q r = Q r - X r * δ r * w₁ r / (3 * β r) := by
    intro r
    rfl
  have hupath : ∀ r : ℝ,
      u r = U r - δ r * w₂ r / (3 * β r) := by
    intro r
    rfl
  have hqraw' := hqraw.congrFunction hqpath
  have huRaw' := huRaw.congrFunction hupath
  have hq : HasQuadraticGerm q 1 0
      ((24 * J * b ^ 2 - 4 * P * b ^ 2 + 384 * b ^ 2 - 81) / 18) := by
    apply hqraw'.congrCoefficients
    · ring
    · ring
    · ring
  have hu : HasQuadraticGerm u 0
      (-b * (6 * J - P + 60) / 9)
      (-(3 * P * J * b ^ 2 + 288 * J * b ^ 2 - P ^ 2 * b ^ 2 +
          48 * P * b ^ 2 + 1314 * b ^ 2 - 162) / 27) := by
    apply huRaw'.congrCoefficients
    · ring
    · ring
    · ring
  have hApath : ∀ r : ℝ,
      A r = (independentSecondResiduals θ.1 r (L r) (H r) (Q r) (U r)).1 := by
    intro r
    simp [b, A, independentSecondResiduals, β, γ, w₁, w₂, X, K]
  have hCpath : ∀ r : ℝ,
      C r = (independentSecondResiduals θ.1 r (L r) (H r) (Q r) (U r)).2.1 := by
    intro r
    simp [b, C, independentSecondResiduals, β, γ, w₁, w₂, X, K]
  have hDpath : ∀ r : ℝ,
      D r = (independentSecondResiduals θ.1 r (L r) (H r) (Q r) (U r)).2.2 := by
    intro r
    simp [b, D, independentSecondResiduals, β, γ, w₁, w₂, X, K]
  have hqpath : ∀ r : ℝ,
      q r = (independentSecondGradientResiduals θ.1 r (L r) (H r) (Q r) (U r)).1 := by
    intro r
    simp [b, q, independentSecondGradientResiduals, threeβ, δ, β, w₁, w₂, X, K]
  have hupath : ∀ r : ℝ,
      u r = (independentSecondGradientResiduals θ.1 r (L r) (H r) (Q r) (U r)).2 := by
    intro r
    simp [b, u, independentSecondGradientResiduals, threeβ, δ, β, w₁, w₂, X, K]
  have hAout := hA.congrFunction (fun r ↦ (hApath r).symm)
  have hCout := hC.congrFunction (fun r ↦ (hCpath r).symm)
  have hDout := hD.congrFunction (fun r ↦ (hDpath r).symm)
  have hqout := hq.congrFunction (fun r ↦ (hqpath r).symm)
  have huout := hu.congrFunction (fun r ↦ (hupath r).symm)
  have hAout' : HasQuadraticGerm
      (fun r ↦
        (independentSecondResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).1)
      6 (θ.1 * (30 * θ.2.2 + 7 * θ.2.1 + 204) / 3)
        ((12 * θ.2.2 ^ 2 * θ.1 ^ 2 + 11 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
            540 * θ.2.2 * θ.1 ^ 2 - θ.2.1 ^ 2 * θ.1 ^ 2 +
            78 * θ.2.1 * θ.1 ^ 2 + 2058 * θ.1 ^ 2 - 66) / 3) := by
    apply hAout.congrCoefficients
    · rfl
    · dsimp [b, P, J]
    · dsimp [b, P, J]
  have hCout' : HasQuadraticGerm
      (fun r ↦
        (independentSecondResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).2.1)
      2 (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3)
        ((3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 432 * θ.2.2 * θ.1 ^ 2 -
            θ.2.1 ^ 2 * θ.1 ^ 2 + 72 * θ.2.1 * θ.1 ^ 2 +
            2538 * θ.1 ^ 2 - 126) / 9) := by
    apply hCout.congrCoefficients
    · rfl
    · dsimp [b, P, J]
    · dsimp [b, P, J]
  have hDout' : HasQuadraticGerm
      (fun r ↦
        (independentSecondResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).2.2)
      1 (8 * θ.1)
        (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
            78 * θ.1 ^ 2 - 3) / 3) := by
    apply hDout.congrCoefficients
    · rfl
    · dsimp [b]
    · dsimp [b, P, J]
  have hqout' : HasQuadraticGerm
      (fun r ↦
        (independentSecondGradientResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).1)
      1 0 ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
        384 * θ.1 ^ 2 - 81) / 18) := by
    apply hqout.congrCoefficients
    · rfl
    · rfl
    · dsimp [b, P, J]
  have huout' : HasQuadraticGerm
      (fun r ↦
        (independentSecondGradientResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).2)
      0 (-θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9)
        (-(3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 288 * θ.2.2 * θ.1 ^ 2 -
            θ.2.1 ^ 2 * θ.1 ^ 2 + 48 * θ.2.1 * θ.1 ^ 2 +
            1314 * θ.1 ^ 2 - 162) / 27) := by
    apply huout.congrCoefficients
    · rfl
    · dsimp [b, P, J]
    · dsimp [b, P, J]
  exact ⟨hAout', hCout', hDout', hqout', huout'⟩

/-- For every parameter triple, the low coordinate of the normalized second
gradient along the independent-radius path has a quadratic germ at zero
with constant coefficient 1, zero linear coefficient and the stated
quadratic coefficient. -/
theorem independentRadiusSecondGradientLow_quadraticGerm
    (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
      (fun r ↦ (independentRadiusSecondGradient (θ, r)).1)
      1 0 ((θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18) := by
  obtain ⟨hA, hC, hD, hq, hu⟩ :=
    independentRadiusSecondComponentQuadraticGerms θ
  let radius : ℝ → ℝ := fun r ↦ r
  let residualA : ℝ → ℝ := fun r ↦
    (independentSecondResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).1
  let residualC : ℝ → ℝ := fun r ↦
    (independentSecondResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).2.1
  let residualD : ℝ → ℝ := fun r ↦
    (independentSecondResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).2.2
  let residualQ : ℝ → ℝ := fun r ↦
    (independentSecondGradientResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).1
  let residualU : ℝ → ℝ := fun r ↦
    (independentSecondGradientResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).2
  have hA' : HasQuadraticGerm residualA 6
      (θ.1 * (30 * θ.2.2 + 7 * θ.2.1 + 204) / 3)
      ((12 * θ.2.2 ^ 2 * θ.1 ^ 2 + 11 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
          540 * θ.2.2 * θ.1 ^ 2 - θ.2.1 ^ 2 * θ.1 ^ 2 +
          78 * θ.2.1 * θ.1 ^ 2 + 2058 * θ.1 ^ 2 - 66) / 3) := by
    simpa only [residualA] using hA
  have hC' : HasQuadraticGerm residualC 2
      (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3)
      ((3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 432 * θ.2.2 * θ.1 ^ 2 -
          θ.2.1 ^ 2 * θ.1 ^ 2 + 72 * θ.2.1 * θ.1 ^ 2 +
          2538 * θ.1 ^ 2 - 126) / 9) := by
    simpa only [residualC] using hC
  have hD' : HasQuadraticGerm residualD 1 (8 * θ.1)
      (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
        78 * θ.1 ^ 2 - 3) / 3) := by
    simpa only [residualD] using hD
  have hq' : HasQuadraticGerm residualQ 1 0
      ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
        384 * θ.1 ^ 2 - 81) / 18) := by
    simpa only [residualQ] using hq
  have hu' : HasQuadraticGerm residualU 0
      (-θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9)
      (-(3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 288 * θ.2.2 * θ.1 ^ 2 -
        θ.2.1 ^ 2 * θ.1 ^ 2 + 48 * θ.2.1 * θ.1 ^ 2 +
        1314 * θ.1 ^ 2 - 162) / 27) := by
    simpa only [residualU] using hu
  have hradius : HasQuadraticGerm radius 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp [radius, quadraticModel]
  let metricA : ℝ → ℝ := fun r ↦ radius r * radius r * residualA r
  let metricC : ℝ → ℝ := fun r ↦ radius r * residualC r
  let metricD : ℝ → ℝ := residualD
  let gradientQ : ℝ → ℝ := residualQ
  let gradientU : ℝ → ℝ := residualU
  have hmetricARaw := (hradius.mul hradius).mul hA'
  have hmetricAPath : ∀ r : ℝ,
      metricA r = radius r * radius r * residualA r := by
    intro r
    rfl
  have hmetricACoeff := hmetricARaw.congrFunction hmetricAPath
  have hmetricA : HasQuadraticGerm metricA 0 0 6 := by
    apply hmetricACoeff.congrCoefficients
    · ring
    · ring
    · ring
  have hmetricCRaw := hradius.mul hC'
  have hmetricCPath : ∀ r : ℝ,
      metricC r = radius r * residualC r := by
    intro r
    rfl
  have hmetricCCoeff := hmetricCRaw.congrFunction hmetricCPath
  have hmetricC : HasQuadraticGerm metricC 0 2
      (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3) := by
    apply hmetricCCoeff.congrCoefficients
    · ring
    · ring
    · ring
  have hmetricD : HasQuadraticGerm metricD 1 (8 * θ.1)
      (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
        78 * θ.1 ^ 2 - 3) / 3) := by
    simpa only [metricD] using hD'
  have hgradientQ : HasQuadraticGerm gradientQ 1 0
      ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
        384 * θ.1 ^ 2 - 81) / 18) := by
    simpa only [gradientQ] using hq'
  have hgradientU : HasQuadraticGerm gradientU 0
      (-θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9)
      (-(3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 288 * θ.2.2 * θ.1 ^ 2 -
        θ.2.1 ^ 2 * θ.1 ^ 2 + 48 * θ.2.1 * θ.1 ^ 2 +
        1314 * θ.1 ^ 2 - 162) / 27) := by
    simpa only [gradientU] using hu'
  have hchartIdentity : ∀ (b : ℝ) (L H Q U : ℝ → ℝ) (r : ℝ),
      lowGradientChartPath
          (fun s ↦ s)
          (fun s ↦ s * s * (independentSecondResiduals b s (L s) (H s) (Q s) (U s)).1)
          (fun s ↦ s * (independentSecondResiduals b s (L s) (H s) (Q s) (U s)).2.1)
          (fun s ↦ (independentSecondResiduals b s (L s) (H s) (Q s) (U s)).2.2)
          (fun s ↦ (independentSecondGradientResiduals b s (L s) (H s) (Q s) (U s)).1)
          (fun s ↦ (independentSecondGradientResiduals b s (L s) (H s) (Q s) (U s)).2) r =
        (independentSecondGradientFactors b r (L r) (H r) (Q r) (U r)).1 := by
    intro b L H Q U r
    simp only [lowGradientChartPath, independentSecondGradientFactors,
      RealSymmetric2.gap_apply, RealSymmetric2.low_apply,
      RealSymmetric2.lowDenom_apply, pow_two]
    ring_nf
  have hpath : ∀ r : ℝ,
      lowGradientChartPath radius metricA metricC metricD gradientQ gradientU r =
        (independentRadiusSecondGradient (θ, r)).1 := by
    intro r
    change lowGradientChartPath
        (fun s : ℝ ↦ s)
        (fun s ↦ s * s * residualA s)
        (fun s ↦ s * residualC s)
        residualD residualQ residualU r =
      (independentSecondGradientFactors θ.1 r
        (independentRadiusFirstSpectral (θ, r)).1
        (independentRadiusFirstSpectral (θ, r)).2
        (independentRadiusFirstGradient (θ, r)).1
        (independentRadiusFirstGradient (θ, r)).2).1
    have hidentity := hchartIdentity θ.1
      (fun s ↦ (independentRadiusFirstSpectral (θ, s)).1)
      (fun s ↦ (independentRadiusFirstSpectral (θ, s)).2)
      (fun s ↦ (independentRadiusFirstGradient (θ, s)).1)
      (fun s ↦ (independentRadiusFirstGradient (θ, s)).2) r
    simpa only [residualA, residualC, residualD, residualQ, residualU] using hidentity
  exact independentRadiusSecondGradientLow_explicitCertificates
    θ hradius hmetricA hmetricC hmetricD hgradientQ hgradientU hpath

/-- Quadratic germs of the five residual and gradient paths with constant coefficients
6, 2, 1, 1 and 0 and zero linear coefficient for the fourth path determine the
quadratic germs of the two normalized spectral factors and the two oriented gradient
factors through their eigenvalue and eigenframe quotients. -/
theorem independentSecondFactorQuadraticGerms_of_residualGerms
    {A C D q u : ℝ → ℝ}
    {a₁ a₂ c₁ c₂ d₁ d₂ q₂ u₁ u₂ : ℝ}
    (hA : HasQuadraticGerm A 6 a₁ a₂)
    (hC : HasQuadraticGerm C 2 c₁ c₂)
    (hD : HasQuadraticGerm D 1 d₁ d₂)
    (hq : HasQuadraticGerm q 1 0 q₂)
    (hu : HasQuadraticGerm u 0 u₁ u₂) :
    HasQuadraticGerm
        (fun r ↦
          let t := (A r, C r, D r)
          let high := RealSymmetric2.high (r ^ 2 * t.1) (r * t.2.1) t.2.2
          (t.1 * t.2.2 - t.2.1 ^ 2) / high)
        2 (a₁ + 4 * d₁ - 4 * c₁)
          (a₂ + 4 * d₂ - 4 * d₁ ^ 2 - c₁ ^ 2 - 4 * c₂ + 4 * c₁ * d₁ - 8) ∧
      HasQuadraticGerm
        (fun r ↦
          let t := (A r, C r, D r)
          RealSymmetric2.high (r ^ 2 * t.1) (r * t.2.1) t.2.2)
        1 d₁ (4 + d₂) ∧
      HasQuadraticGerm
        (fun r ↦
          let t := (A r, C r, D r)
          let qv := q r
          let uv := u r
          let low := RealSymmetric2.low (r ^ 2 * t.1) (r * t.2.1) t.2.2
          let denom := RealSymmetric2.lowDenom (r ^ 2 * t.1) (r * t.2.1) t.2.2
          ((t.2.2 - low) * qv - r ^ 2 * t.2.1 * uv) / denom)
        1 0 (q₂ - 2) ∧
      HasQuadraticGerm
        (fun r ↦
          let t := (A r, C r, D r)
          let qv := q r
          let uv := u r
          let low := RealSymmetric2.low (r ^ 2 * t.1) (r * t.2.1) t.2.2
          let denom := RealSymmetric2.lowDenom (r ^ 2 * t.1) (r * t.2.1) t.2.2
          (t.2.1 * qv + (t.2.2 - low) * uv) / denom)
        2 (c₁ + u₁ - 2 * d₁)
          (2 * q₂ + c₂ + u₂ + d₁ * u₁ + 2 * d₁ ^ 2 - 2 * d₂ -
            d₁ * (c₁ + u₁)) := by
  let X : ℝ → ℝ := fun r ↦ r
  have hX : HasQuadraticGerm X 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp [X, quadraticModel]
  have hX2 := hX.mul hX
  let mA : ℝ → ℝ := fun r ↦ X r * X r * A r
  let mC : ℝ → ℝ := fun r ↦ X r * C r
  let mD : ℝ → ℝ := D
  have hmARaw := hX2.mul hA
  have hmAPath : ∀ r : ℝ, mA r = X r * X r * A r := by
    intro r
    rfl
  have hmA := hmARaw.congrFunction hmAPath
  have hmA' : HasQuadraticGerm mA 0 0 6 := by
    apply hmA.congrCoefficients
    · ring
    · ring
    · ring
  have hmCRaw := hX.mul hC
  have hmCPath : ∀ r : ℝ, mC r = X r * C r := by
    intro r
    rfl
  have hmC := hmCRaw.congrFunction hmCPath
  have hmC' : HasQuadraticGerm mC 0 2 c₁ := by
    apply hmC.congrCoefficients
    · ring
    · ring
    · ring
  have hmD : HasQuadraticGerm mD 1 d₁ d₂ := by
    simpa only [mD] using hD
  let rad : ℝ → ℝ := fun r ↦ (mA r - mD r) ^ 2 + 4 * (mC r) ^ 2
  have hradRaw := ((hmA'.sub hmD).mul (hmA'.sub hmD)).add
    ((hmC'.mul hmC').constMul 4)
  have hradPath : ∀ r : ℝ,
      rad r = (mA r - mD r) * (mA r - mD r) +
        4 * (mC r * mC r) := by
    intro r
    simp [rad, pow_two]
  have hrad := hradRaw.congrFunction hradPath
  have hrad' : HasQuadraticGerm rad 1 (2 * d₁) (d₁ ^ 2 + 2 * d₂ + 4) := by
    apply hrad.congrCoefficients
    · ring
    · ring
    · ring
  let gap : ℝ → ℝ := fun r ↦ Real.sqrt (rad r)
  have hgap := hrad'.sqrtOne
  have hgap' : HasQuadraticGerm gap 1 d₁ (d₂ + 2) := by
    apply hgap.congrCoefficients
    · rfl
    · ring
    · ring
  let high : ℝ → ℝ := fun r ↦ (mA r + mD r + gap r) / 2
  let low : ℝ → ℝ := fun r ↦ (mA r + mD r - gap r) / 2
  have hhalf := HasQuadraticGerm.model (1 / 2 : ℝ) 0 0
  have hhighRaw := ((hmA'.add hmD).add hgap').mul hhalf
  have hhighPath : ∀ r : ℝ,
      high r = (mA r + mD r + gap r) * quadraticModel (1 / 2) 0 0 r := by
    intro r
    simp [high, quadraticModel]
    ring
  have hhigh := hhighRaw.congrFunction hhighPath
  have hhigh' : HasQuadraticGerm high 1 d₁ (4 + d₂) := by
    apply hhigh.congrCoefficients
    · ring
    · ring
    · ring
  have hlowRaw := ((hmA'.add hmD).sub hgap').mul hhalf
  have hlowPath : ∀ r : ℝ,
      low r = (mA r + mD r - gap r) * quadraticModel (1 / 2) 0 0 r := by
    intro r
    simp [low, quadraticModel]
    ring
  have hlow := hlowRaw.congrFunction hlowPath
  have hlow' : HasQuadraticGerm low 0 0 2 := by
    apply hlow.congrCoefficients
    · ring
    · ring
    · ring
  let spectralNumerator : ℝ → ℝ := fun r ↦ A r * D r - C r * C r
  have hnumRaw := (hA.mul hD).sub (hC.mul hC)
  have hnumPath : ∀ r : ℝ,
      spectralNumerator r = A r * D r - C r * C r := by
    intro r
    simp [spectralNumerator, pow_two]
  have hnum := hnumRaw.congrFunction hnumPath
  have hnum' : HasQuadraticGerm spectralNumerator 2
      (a₁ + 6 * d₁ - 4 * c₁)
      (a₂ + 6 * d₂ + a₁ * d₁ - c₁ ^ 2 - 4 * c₂) := by
    apply hnum.congrCoefficients
    · ring
    · ring
    · ring
  have hhighBase : (1 : ℝ) ≠ 0 := by norm_num
  let spectralLow : ℝ → ℝ := fun r ↦ spectralNumerator r / high r
  have hlowSpectralRaw := hnum'.div hhigh' hhighBase
  have hlowSpectralPath : ∀ r : ℝ,
      spectralLow r = spectralNumerator r / high r := by
    intro r
    rfl
  have hlowSpectral := hlowSpectralRaw.congrFunction hlowSpectralPath
  have hlowSpectral' : HasQuadraticGerm spectralLow 2
      (a₁ + 4 * d₁ - 4 * c₁)
      (a₂ + 4 * d₂ - 4 * d₁ ^ 2 - c₁ ^ 2 - 4 * c₂ + 4 * c₁ * d₁ - 8) := by
    apply hlowSpectral.congrCoefficients
    · ring
    · ring
    · ring
  let denomRad : ℝ → ℝ := fun r ↦ (mD r - low r) ^ 2 + (mC r) ^ 2
  have hdenRadRaw := ((hmD.sub hlow').mul (hmD.sub hlow')).add (hmC'.mul hmC')
  have hdenRadPath : ∀ r : ℝ,
      denomRad r = (mD r - low r) * (mD r - low r) + mC r * mC r := by
    intro r
    simp [denomRad, pow_two]
  have hdenRad := hdenRadRaw.congrFunction hdenRadPath
  have hdenRad' : HasQuadraticGerm denomRad 1 (2 * d₁) (d₁ ^ 2 + 2 * d₂) := by
    apply hdenRad.congrCoefficients
    · ring
    · ring
    · ring
  let denom : ℝ → ℝ := fun r ↦ Real.sqrt (denomRad r)
  have hdenom := hdenRad'.sqrtOne
  have hdenom' : HasQuadraticGerm denom 1 d₁ d₂ := by
    apply hdenom.congrCoefficients
    · rfl
    · ring
    · ring
  have hdenBase : (1 : ℝ) ≠ 0 := by norm_num
  let lowNumerator : ℝ → ℝ := fun r ↦
    (mD r - low r) * q r - X r * X r * C r * u r
  have hlowNumRaw := (hmD.sub hlow').mul hq
  have hvanishing := (((hX2.mul hC).mul hu))
  have hlowNumCombined := hlowNumRaw.sub hvanishing
  have hlowNumPath : ∀ r : ℝ,
      lowNumerator r = (mD r - low r) * q r - X r * X r * C r * u r := by
    intro r
    simp [lowNumerator, pow_two]
  have hlowNum := hlowNumCombined.congrFunction hlowNumPath
  have hlowNum' : HasQuadraticGerm lowNumerator 1 d₁ (q₂ + d₂ - 2) := by
    apply hlowNum.congrCoefficients
    · ring
    · ring
    · ring
  let lowGradient : ℝ → ℝ := fun r ↦ lowNumerator r / denom r
  have hlowGradientRaw := hlowNum'.div hdenom' hdenBase
  have hlowGradientPath : ∀ r : ℝ,
      lowGradient r = lowNumerator r / denom r := by
    intro r
    rfl
  have hlowGradient := hlowGradientRaw.congrFunction hlowGradientPath
  have hlowGradient' : HasQuadraticGerm lowGradient 1 0 (q₂ - 2) := by
    apply hlowGradient.congrCoefficients
    · ring
    · ring
    · ring
  let highNumerator : ℝ → ℝ := fun r ↦ C r * q r + (mD r - low r) * u r
  have hhighNumRaw := (hC.mul hq).add ((hmD.sub hlow').mul hu)
  have hhighNumPath : ∀ r : ℝ,
      highNumerator r = C r * q r + (mD r - low r) * u r := by
    intro r
    simp [highNumerator]
  have hhighNum := hhighNumRaw.congrFunction hhighNumPath
  have hhighNum' : HasQuadraticGerm highNumerator 2 (c₁ + u₁)
      (2 * q₂ + c₂ + u₂ + d₁ * u₁) := by
    apply hhighNum.congrCoefficients
    · ring
    · ring
    · ring
  let highGradient : ℝ → ℝ := fun r ↦ highNumerator r / denom r
  have hhighGradientRaw := hhighNum'.div hdenom' hdenBase
  have hhighGradientPath : ∀ r : ℝ,
      highGradient r = highNumerator r / denom r := by
    intro r
    rfl
  have hhighGradient := hhighGradientRaw.congrFunction hhighGradientPath
  have hhighGradient' : HasQuadraticGerm highGradient 2 (c₁ + u₁ - 2 * d₁)
      (2 * q₂ + c₂ + u₂ + d₁ * u₁ + 2 * d₁ ^ 2 - 2 * d₂ -
        d₁ * (c₁ + u₁)) := by
    apply hhighGradient.congrCoefficients
    · ring
    · ring
    · ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hlowSpectral'.congrFunction
    intro r
    simp [spectralLow, independentSecondSpectralFactors, low, high,
      rad, gap, denomRad, denom, mA, mC, mD, X, spectralNumerator,
      RealSymmetric2.high_apply, RealSymmetric2.gap_apply, pow_two]
    ring_nf
  · apply hhigh'.congrFunction
    intro r
    simp [high, independentSecondSpectralFactors, low, rad, gap, mA, mC, mD, X,
      RealSymmetric2.high_apply, RealSymmetric2.gap_apply, pow_two]
    ring_nf
  · apply hlowGradient'.congrFunction
    intro r
    simp [lowGradient, independentSecondGradientFactors, low, denom,
      denomRad, rad, gap, mA, mC, mD, X, lowNumerator,
      RealSymmetric2.low_apply, RealSymmetric2.lowDenom_apply,
      RealSymmetric2.gap_apply, pow_two]
    ring_nf
  · apply hhighGradient'.congrFunction
    intro r
    simp [highGradient, independentSecondGradientFactors, low, denom,
      denomRad, rad, gap, mA, mC, mD, X, highNumerator,
      RealSymmetric2.low_apply, RealSymmetric2.lowDenom_apply,
      RealSymmetric2.gap_apply, pow_two]
    ring_nf

/-- For every parameter triple, the two spectral and two oriented gradient factors
of the second leg along the independent-radius path have the stated explicit
quadratic germs at zero. -/
theorem independentRadiusSecondFactorQuadraticGerms
    (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
        (fun r ↦ (independentRadiusSecondSpectral (θ, r)).1)
        2 (θ.1 * (2 * θ.2.2 + θ.2.1 - 12))
        ((3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 - 84 * θ.2.2 * θ.1 ^ 2 -
            26 * θ.2.1 * θ.1 ^ 2 - 510 * θ.1 ^ 2 + 30) / 3) ∧
      HasQuadraticGerm
        (fun r ↦ (independentRadiusSecondSpectral (θ, r)).2)
        1 (8 * θ.1)
        (4 * θ.1 ^ 2 * (6 * θ.2.2 + θ.2.1 + 78) / 3) ∧
      HasQuadraticGerm
        (fun r ↦ (independentRadiusSecondGradient (θ, r)).1)
        1 0 ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
          384 * θ.1 ^ 2 - 117) / 18) ∧
      HasQuadraticGerm
        (fun r ↦ (independentRadiusSecondGradient (θ, r)).2)
        2 (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 12) / 9)
        ((6 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 216 * θ.2.2 * θ.1 ^ 2 -
            2 * θ.2.1 ^ 2 * θ.1 ^ 2 + 12 * θ.2.1 * θ.1 ^ 2 -
            756 * θ.1 ^ 2 - 243) / 27) := by
  let residualA : ℝ → ℝ := fun r ↦
    (independentSecondResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).1
  let residualC : ℝ → ℝ := fun r ↦
    (independentSecondResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).2.1
  let residualD : ℝ → ℝ := fun r ↦
    (independentSecondResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).2.2
  let residualQ : ℝ → ℝ := fun r ↦
    (independentSecondGradientResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).1
  let residualU : ℝ → ℝ := fun r ↦
    (independentSecondGradientResiduals θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2).2
  let lowFactorModel : ℝ → ℝ := fun r ↦
    let t := (residualA r, residualC r, residualD r)
    let high := RealSymmetric2.high (r ^ 2 * t.1) (r * t.2.1) t.2.2
    (t.1 * t.2.2 - t.2.1 ^ 2) / high
  let highFactorModel : ℝ → ℝ := fun r ↦
    let t := (residualA r, residualC r, residualD r)
    RealSymmetric2.high (r ^ 2 * t.1) (r * t.2.1) t.2.2
  let highGradientModel : ℝ → ℝ := fun r ↦
    let t := (residualA r, residualC r, residualD r)
    let qv := residualQ r
    let uv := residualU r
    let low := RealSymmetric2.low (r ^ 2 * t.1) (r * t.2.1) t.2.2
    let denom := RealSymmetric2.lowDenom (r ^ 2 * t.1) (r * t.2.1) t.2.2
    (t.2.1 * qv + (t.2.2 - low) * uv) / denom
  obtain ⟨hA, hC, hD, hq, hu⟩ := independentRadiusSecondComponentQuadraticGerms θ
  have hA' : HasQuadraticGerm residualA 6
      (θ.1 * (30 * θ.2.2 + 7 * θ.2.1 + 204) / 3)
      ((12 * θ.2.2 ^ 2 * θ.1 ^ 2 + 11 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
          540 * θ.2.2 * θ.1 ^ 2 - θ.2.1 ^ 2 * θ.1 ^ 2 +
          78 * θ.2.1 * θ.1 ^ 2 + 2058 * θ.1 ^ 2 - 66) / 3) := by
    simpa only [residualA] using hA
  have hC' : HasQuadraticGerm residualC 2
      (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3)
      ((3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 432 * θ.2.2 * θ.1 ^ 2 -
          θ.2.1 ^ 2 * θ.1 ^ 2 + 72 * θ.2.1 * θ.1 ^ 2 +
          2538 * θ.1 ^ 2 - 126) / 9) := by
    simpa only [residualC] using hC
  have hD' : HasQuadraticGerm residualD 1 (8 * θ.1)
      (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
        78 * θ.1 ^ 2 - 3) / 3) := by
    simpa only [residualD] using hD
  have hq' : HasQuadraticGerm residualQ 1 0
      ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
        384 * θ.1 ^ 2 - 81) / 18) := by
    simpa only [residualQ] using hq
  have hu' : HasQuadraticGerm residualU 0
      (-θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9)
      (-(3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 288 * θ.2.2 * θ.1 ^ 2 -
        θ.2.1 ^ 2 * θ.1 ^ 2 + 48 * θ.2.1 * θ.1 ^ 2 +
        1314 * θ.1 ^ 2 - 162) / 27) := by
    simpa only [residualU] using hu
  obtain ⟨hLow, hHigh, _, hGHigh⟩ :=
    independentSecondFactorQuadraticGerms_of_residualGerms hA' hC' hD' hq' hu'
  have hLowModel : HasQuadraticGerm lowFactorModel 2
      (θ.1 * (30 * θ.2.2 + 7 * θ.2.1 + 204) / 3 + 4 * (8 * θ.1) -
        4 * (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3))
      (((12 * θ.2.2 ^ 2 * θ.1 ^ 2 + 11 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
          540 * θ.2.2 * θ.1 ^ 2 - θ.2.1 ^ 2 * θ.1 ^ 2 +
          78 * θ.2.1 * θ.1 ^ 2 + 2058 * θ.1 ^ 2 - 66) / 3 +
        4 * (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
          78 * θ.1 ^ 2 - 3) / 3) -
        4 * (8 * θ.1) ^ 2 -
        (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3) ^ 2 -
        4 * ((3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 432 * θ.2.2 * θ.1 ^ 2 -
          θ.2.1 ^ 2 * θ.1 ^ 2 + 72 * θ.2.1 * θ.1 ^ 2 +
          2538 * θ.1 ^ 2 - 126) / 9) +
        4 * (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3) * (8 * θ.1) -
        8)) := by
    simpa only [lowFactorModel] using hLow
  have hHighModel : HasQuadraticGerm highFactorModel 1 (8 * θ.1)
      (4 + 4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
        78 * θ.1 ^ 2 - 3) / 3) := by
    simpa only [highFactorModel] using hHigh
  have hGHighModel : HasQuadraticGerm highGradientModel 2
      (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3 +
        -θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9 - 2 * (8 * θ.1))
      (2 * ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
          384 * θ.1 ^ 2 - 81) / 18) +
        (3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 432 * θ.2.2 * θ.1 ^ 2 -
          θ.2.1 ^ 2 * θ.1 ^ 2 + 72 * θ.2.1 * θ.1 ^ 2 +
          2538 * θ.1 ^ 2 - 126) / 9 +
        -(3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 288 * θ.2.2 * θ.1 ^ 2 -
          θ.2.1 ^ 2 * θ.1 ^ 2 + 48 * θ.2.1 * θ.1 ^ 2 +
          1314 * θ.1 ^ 2 - 162) / 27 +
        8 * θ.1 * (-θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9) +
        2 * (8 * θ.1) ^ 2 -
        2 * (4 * (6 * θ.2.2 * θ.1 ^ 2 + θ.2.1 * θ.1 ^ 2 +
          78 * θ.1 ^ 2 - 3) / 3) -
        8 * θ.1 * (θ.1 * (6 * θ.2.2 + θ.2.1 + 84) / 3 +
          -θ.1 * (6 * θ.2.2 - θ.2.1 + 60) / 9)) := by
    simpa only [highGradientModel] using hGHigh
  have hLowCoeff : HasQuadraticGerm lowFactorModel 2
      (θ.1 * (2 * θ.2.2 + θ.2.1 - 12))
      ((3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 - 84 * θ.2.2 * θ.1 ^ 2 -
        26 * θ.2.1 * θ.1 ^ 2 - 510 * θ.1 ^ 2 + 30) / 3) := by
    apply hLowModel.congrCoefficients
    · ring
    · ring
    · ring
  have hHighCoeff : HasQuadraticGerm highFactorModel 1 (8 * θ.1)
      (4 * θ.1 ^ 2 * (6 * θ.2.2 + θ.2.1 + 78) / 3) := by
    apply hHighModel.congrCoefficients
    · rfl
    · rfl
    · ring
  have hGHighCoeff : HasQuadraticGerm highGradientModel 2
      (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 12) / 9)
      ((6 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 216 * θ.2.2 * θ.1 ^ 2 -
        2 * θ.2.1 ^ 2 * θ.1 ^ 2 + 12 * θ.2.1 * θ.1 ^ 2 -
        756 * θ.1 ^ 2 - 243) / 27) := by
    apply hGHighModel.congrCoefficients
    · ring
    · ring
    · ring
  have hLowPath : ∀ r : ℝ,
      (independentRadiusSecondSpectral (θ, r)).1 =
        lowFactorModel r := by
    intro r
    simp [independentRadiusSecondSpectral, independentSecondSpectralFactors,
      lowFactorModel, residualA, residualC, residualD, RealSymmetric2.high_apply,
      RealSymmetric2.gap_apply, pow_two]
  have hHighPath : ∀ r : ℝ,
      (independentRadiusSecondSpectral (θ, r)).2 =
        highFactorModel r := by
    intro r
    simp [independentRadiusSecondSpectral, independentSecondSpectralFactors,
      highFactorModel, residualA, residualC, residualD, RealSymmetric2.high_apply,
      RealSymmetric2.gap_apply, pow_two]
  have hGHighPath : ∀ r : ℝ,
      (independentRadiusSecondGradient (θ, r)).2 =
        highGradientModel r := by
    intro r
    simp [independentRadiusSecondGradient, independentSecondGradientFactors,
      highGradientModel, residualA, residualC, residualD, residualQ, residualU,
      RealSymmetric2.low_apply, RealSymmetric2.lowDenom_apply,
      RealSymmetric2.gap_apply, pow_two]
  refine ⟨hLowCoeff.congrFunction hLowPath,
    hHighCoeff.congrFunction hHighPath,
    ?_, hGHighCoeff.congrFunction hGHighPath⟩
  apply (independentRadiusSecondGradientLow_quadraticGerm θ).congrCoefficients
  · rfl
  · rfl
  · ring

/-- The quotient of the low spectral and gradient factors by the product of the
high factors has the displayed quadratic germ at independent radius zero. -/
theorem independentRadiusRecoveryFactorQuadraticGerm
    (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
      (fun r ↦
        (independentRadiusSecondSpectral (θ, r)).1 *
          (independentRadiusSecondGradient (θ, r)).1 /
          ((independentRadiusSecondSpectral (θ, r)).2 *
            (independentRadiusSecondGradient (θ, r)).2))
      1 (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18)
      (-(36 * θ.2.2 ^ 2 * θ.1 ^ 2 - 21 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
          3636 * θ.2.2 * θ.1 ^ 2 + 4 * θ.2.1 ^ 2 * θ.1 ^ 2 +
          1158 * θ.2.1 * θ.1 ^ 2 - 450 * θ.1 ^ 2 - 486) / 162) := by
  obtain ⟨hsLow, hsHigh, hgLow, hgHigh⟩ :=
    independentRadiusSecondFactorQuadraticGerms θ
  have hfactor := recoveryRadiusQuadraticGerm_of_componentGerms
    hsLow hsHigh hgLow hgHigh
  have hconstant : (1 : ℝ) = 1 := by
    rfl
  have hlinear :
      (2 * 0 + θ.1 * (2 * θ.2.2 + θ.2.1 - 12) -
        (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 12) / 9 + 2 * (8 * θ.1))) / 2 =
        θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18 := by
    ring
  have hquadratic :
      (2 * (2 * ((24 * θ.2.2 * θ.1 ^ 2 - 4 * θ.2.1 * θ.1 ^ 2 +
          384 * θ.1 ^ 2 - 117) / 18) +
          θ.1 * (2 * θ.2.2 + θ.2.1 - 12) * 0 +
          (3 * θ.2.1 * θ.2.2 * θ.1 ^ 2 - 84 * θ.2.2 * θ.1 ^ 2 -
            26 * θ.2.1 * θ.1 ^ 2 - 510 * θ.1 ^ 2 + 30) / 3) -
        (2 * 0 + θ.1 * (2 * θ.2.2 + θ.2.1 - 12)) *
          (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 12) / 9 + 2 * (8 * θ.1)) +
        (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 12) / 9 + 2 * (8 * θ.1)) ^ 2 -
        2 * ((6 * θ.2.1 * θ.2.2 * θ.1 ^ 2 + 216 * θ.2.2 * θ.1 ^ 2 -
            2 * θ.2.1 ^ 2 * θ.1 ^ 2 + 12 * θ.2.1 * θ.1 ^ 2 -
            756 * θ.1 ^ 2 - 243) / 27 +
          (8 * θ.1) * (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 12) / 9) +
          2 * (4 * θ.1 ^ 2 * (6 * θ.2.2 + θ.2.1 + 78) / 3))) / 4 =
      -(36 * θ.2.2 ^ 2 * θ.1 ^ 2 - 21 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
          3636 * θ.2.2 * θ.1 ^ 2 + 4 * θ.2.1 ^ 2 * θ.1 ^ 2 +
          1158 * θ.2.1 * θ.1 ^ 2 - 450 * θ.1 ^ 2 - 486) / 162 := by
    ring
  exact hfactor.congrCoefficients hconstant hlinear hquadratic

/-- Multiplying the recovered radius factor by the independent radius shifts its
constant and linear coefficients to the linear and quadratic coefficients of
the recovered radius path at zero. -/
theorem independentRadiusRecoveredRadiusQuadraticGerm
    (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
      (fun r ↦ r *
        ((independentRadiusSecondSpectral (θ, r)).1 *
          (independentRadiusSecondGradient (θ, r)).1 /
          ((independentRadiusSecondSpectral (θ, r)).2 *
            (independentRadiusSecondGradient (θ, r)).2)))
      0 1 (θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18) := by
  obtain ⟨hsLow, hsHigh, hgLow, hgHigh⟩ :=
    independentRadiusSecondFactorQuadraticGerms θ
  have hpath := recoveryRadiusPathQuadraticGerm_of_componentGerms
    hsLow hsHigh hgLow hgHigh
  have hconstant : (0 : ℝ) = 0 := by
    rfl
  have hlinear : (1 : ℝ) = 1 := by
    rfl
  have hquadratic :
      (2 * 0 + θ.1 * (2 * θ.2.2 + θ.2.1 - 12) -
        (4 * θ.1 * (3 * θ.2.2 + θ.2.1 + 12) / 9 + 2 * (8 * θ.1))) / 2 =
        θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18 := by
    ring
  exact hpath.congrCoefficients hconstant hlinear hquadratic

end DFP.TwoLeg.Mixed
