/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gateaux.LineDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Gâteaux differentiable map that fails to be continuous

The function on the Euclidean plane given by `x³ y / (x⁶ + y²)` off the
origin and zero at the origin has derivative zero along every line through
the origin. Along the cubic curve `(t, t³)` its value is one half for every
nonzero `t`. This proves discontinuity and hence failure of Fréchet
differentiability. The module also transports the example to a one-dimensional
Euclidean codomain.
-/

@[expose] public section

open scoped Topology

/-- The scalar function that is zero at the origin and elsewhere equals
`x₀³ x₁ / (x₀⁶ + x₁²)`. All its line derivatives at the origin vanish, although it is discontinuous there. -/
noncomputable def gateauxNotFrechetCounterexampleScalar :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦
    if x = 0 then 0 else (x 0) ^ 3 * x 1 / ((x 0) ^ 6 + (x 1) ^ 2)

/-- The restriction of the scalar polynomial-ratio function to any line through
the origin has derivative zero at parameter zero. -/
lemma gateauxCounterexampleScalar_hasDerivAt_zeroAlongLine
    (d : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gateauxNotFrechetCounterexampleScalar (t • d)) 0 0 := by
  by_cases hd1 : d 1 = 0
  · -- If the second coordinate vanishes, the pulled-back scalar counterexample is identically `0`.
    have hzero :
        (fun t : ℝ ↦ gateauxNotFrechetCounterexampleScalar (t • d)) = fun _ : ℝ ↦ 0 := by
      funext t
      simp [gateauxNotFrechetCounterexampleScalar, hd1]
    simpa [hzero] using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  · -- Otherwise the pullback factors as `t^2` times a differentiable quotient
    -- with nonzero denominator.
    have hrewrite :
        (fun t : ℝ ↦ gateauxNotFrechetCounterexampleScalar (t • d)) =
          fun t : ℝ ↦
            t ^ 2 * (((d 0) ^ 3 * d 1) / (t ^ 4 * (d 0) ^ 6 + (d 1) ^ 2)) := by
      funext t
      by_cases ht : t = 0
      · simp [gateauxNotFrechetCounterexampleScalar, ht]
      · have htd : (t • d : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
          intro htd0
          have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) htd0
          exact hd1 <| (mul_eq_zero.mp (by simpa using hcoord)).resolve_left ht
        have horigden : ((t * d 0) ^ 6 + (t * d 1) ^ 2) ≠ 0 := by
          have hnonneg : 0 ≤ (t * d 0) ^ 6 := by positivity
          have hpos : 0 < (t * d 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht hd1)
          exact ne_of_gt (by nlinarith)
        have hnewden : (t ^ 4 * (d 0) ^ 6 + (d 1) ^ 2) ≠ 0 := by
          have hnonneg : 0 ≤ t ^ 4 * (d 0) ^ 6 := by positivity
          have hpos : 0 < (d 1) ^ 2 := sq_pos_of_ne_zero hd1
          exact ne_of_gt (by nlinarith)
        simp [gateauxNotFrechetCounterexampleScalar, htd]
        field_simp [horigden, hnewden] <;> ring
    have hden0 : (0 ^ 4 * (d 0) ^ 6 + (d 1) ^ 2 : ℝ) ≠ 0 := by
      simpa using pow_ne_zero 2 hd1
    have hmodel :
        HasDerivAt
          (fun t : ℝ ↦ t ^ 2 * (((d 0) ^ 3 * d 1) / (t ^ 4 * (d 0) ^ 6 + (d 1) ^ 2)))
          0
          0 := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have hquot :
          DifferentiableAt ℝ
            (fun t : ℝ ↦ ((d 0) ^ 3 * d 1) / (t ^ 4 * (d 0) ^ 6 + (d 1) ^ 2))
            0 := by
        have hnum :
            DifferentiableAt ℝ (fun _ : ℝ ↦ (d 0) ^ 3 * d 1) 0 := by
          fun_prop
        have hden :
            DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 4 * (d 0) ^ 6 + (d 1) ^ 2) 0 := by
          fun_prop
        exact hnum.div hden hden0
      have hmul :
          HasDerivAt
            (((fun t : ℝ ↦ t ^ 2) *
              fun t : ℝ ↦ ((d 0) ^ 3 * d 1) / (t ^ 4 * (d 0) ^ 6 + (d 1) ^ 2)))
            0
            0 := by
        simpa using hsq.mul hquot.hasDerivAt
      exact hmul
    simpa [hrewrite] using hmodel

/-- The cubic path with coordinates `(u, u³)` through the origin in the Euclidean plane. -/
noncomputable def gateauxCounterexampleCubicPath (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (u ^ 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The scalar polynomial-ratio function takes the value `1 / 2` along the cubic path
at every nonzero parameter. -/
lemma gateauxCounterexampleScalar_path_eq_half
    {u : ℝ} (hu : u ≠ 0) :
    gateauxNotFrechetCounterexampleScalar (gateauxCounterexampleCubicPath u) = (1 / 2 : ℝ) := by
  have hvec : gateauxCounterexampleCubicPath u ≠ 0 := by
    intro hvec0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hvec0
    simp [gateauxCounterexampleCubicPath, hu] at hcoord
  have hden : (u ^ 6 + (u ^ 3) ^ 2 : ℝ) ≠ 0 := by
    have hpos : 0 < u ^ 6 := by positivity
    nlinarith
  rw [gateauxNotFrechetCounterexampleScalar, ite_eq_right hvec]
  simp [gateauxCounterexampleCubicPath]
  field_simp [hden, hu] <;> ring

/-- The scalar polynomial-ratio function has the zero continuous linear map as its
Gâteaux derivative at the origin on the whole Euclidean plane. -/
theorem gateauxCounterexampleScalar_isGateauxDerivativeWithinAt :
    IsGateauxDerivativeWithinAt ℝ Set.univ gateauxNotFrechetCounterexampleScalar 0 0 := by
  intro d
  simpa [HasLineDerivWithinAt] using gateauxCounterexampleScalar_hasDerivAt_zeroAlongLine d

/-- The scalar polynomial-ratio function is Gâteaux differentiable at the origin on
the whole Euclidean plane. -/
theorem gateauxCounterexampleScalar_gateauxDifferentiableOnOpenAt :
    GateauxDifferentiableOnOpenAt ℝ Set.univ gateauxNotFrechetCounterexampleScalar 0 :=
  ⟨isOpen_univ, Set.mem_univ _, 0, gateauxCounterexampleScalar_isGateauxDerivativeWithinAt⟩

/-- The scalar polynomial-ratio function is discontinuous at the origin. Its value is
zero there and is `1 / 2` along the cubic path at every nonzero parameter. -/
lemma gateauxCounterexampleScalar_not_continuousAt :
    ¬ ContinuousAt gateauxNotFrechetCounterexampleScalar 0 := by
  intro hcont
  have hpathAt : ContinuousAt gateauxCounterexampleCubicPath 0 := by
    -- The cubic path is a sum of continuous coordinate injections.
    unfold gateauxCounterexampleCubicPath
    exact (continuousAt_id.smul_const _).add
      ((hasDerivAt_pow 3 (0 : ℝ)).continuousAt.smul_const _)
  have hpathZeroVec : gateauxCounterexampleCubicPath 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
    simp [gateauxCounterexampleCubicPath]
  have hpathCont :
      ContinuousAt
        (fun u : ℝ ↦ gateauxNotFrechetCounterexampleScalar (gateauxCounterexampleCubicPath u))
        0 := by
    -- Compose continuity of the scalar counterexample with the cubic path through the origin.
    have houter :
        ContinuousAt gateauxNotFrechetCounterexampleScalar
          (gateauxCounterexampleCubicPath 0) := by
      simpa [hpathZeroVec] using hcont
    exact ContinuousAt.comp houter hpathAt
  have hpathZero :
      gateauxNotFrechetCounterexampleScalar (gateauxCounterexampleCubicPath 0) = 0 := by
    simp [gateauxCounterexampleCubicPath, gateauxNotFrechetCounterexampleScalar]
  have hball :
      Metric.ball (0 : ℝ) (1 / 4) ∈
        nhds (gateauxNotFrechetCounterexampleScalar (gateauxCounterexampleCubicPath 0)) := by
    rw [hpathZero]
    exact Metric.ball_mem_nhds (0 : ℝ) (by norm_num)
  rcases Metric.mem_nhds_iff.mp (hpathCont hball) with ⟨δ, hδpos, hδ⟩
  have hhalf_mem : (δ / 2 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    simp [Metric.mem_ball, abs_of_nonneg, hδpos.le, half_lt_self hδpos]
  have himage_mem := hδ hhalf_mem
  have hhalf_ne : (δ / 2 : ℝ) ≠ 0 := by positivity
  have hvalue :
      gateauxNotFrechetCounterexampleScalar (gateauxCounterexampleCubicPath (δ / 2)) =
        (1 / 2 : ℝ) :=
    gateauxCounterexampleScalar_path_eq_half hhalf_ne
  have : (1 / 2 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 4) := by
    simpa [Metric.mem_ball, hvalue] using himage_mem
  norm_num [Metric.mem_ball, abs_of_nonneg] at this

/-- The scalar polynomial-ratio function fails to be Fréchet differentiable at the origin,
where it is Gâteaux differentiable. -/
theorem gateauxCounterexampleScalar_not_differentiableAt :
    ¬ DifferentiableAt ℝ gateauxNotFrechetCounterexampleScalar 0 :=
  fun hdiff ↦ gateauxCounterexampleScalar_not_continuousAt hdiff.continuousAt

/-- There exists a map from the Euclidean plane to the one-dimensional Euclidean
space that is Gâteaux differentiable at the origin but fails to be Fréchet differentiable there. -/
theorem exists_gateauxDifferentiableAt_not_hasFDerivAt :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1),
      GateauxDifferentiableOnOpenAt ℝ Set.univ F 0 ∧
      ¬ DifferentiableAt ℝ F 0 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ gateauxNotFrechetCounterexampleScalar z • e
  refine ⟨F, ?_, ?_⟩
  · -- The vector-valued counterexample inherits the zero directional
    -- derivatives from the scalar one.
    refine ⟨isOpen_univ, by simp, 0, ?_⟩
    intro d
    have hscalar :
        HasDerivAt (fun t : ℝ ↦ gateauxNotFrechetCounterexampleScalar (t • d)) 0 0 :=
      gateauxCounterexampleScalar_hasDerivAt_zeroAlongLine d
    -- Lift the scalar derivative by multiplying with the fixed codomain vector `e`.
    simpa [F, HasLineDerivWithinAt] using hscalar.smul_const e
  · -- Route correction: refute differentiability by projecting back to the scalar counterexample.
    intro hF
    let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (β := fun _ : Fin 1 => ℝ) 0
    have hscalarDiff :
        DifferentiableAt ℝ gateauxNotFrechetCounterexampleScalar 0 := by
      have hcomp : DifferentiableAt ℝ (fun z ↦ proj (F z)) 0 :=
        proj.hasFDerivAt.differentiableAt.comp 0 hF
      simpa [F, proj, e] using hcomp
    exact gateauxCounterexampleScalar_not_differentiableAt hscalarDiff
