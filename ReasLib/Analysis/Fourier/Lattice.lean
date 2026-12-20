/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier orthogonality on an integer lattice

The integer lattice is embedded coordinatewise into Euclidean space. Its Fourier
characters factor into one-dimensional exponentials on the half-open frequency
cube `[-π, π)^d`, whose volume is `(2π)^d`.

Integrating a character over the cube gives its volume at zero frequency and zero
at every other integer frequency. The coordinate product measure and this
orthogonality identity give the integral needed for lattice Fourier inversion.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory
open scoped BigOperators
open scoped RealInnerProductSpace

noncomputable section

/-- The canonical embedding of the lattice `ℤ^d` into the Euclidean space `ℝ^d`. -/
abbrev latticeEmbedding {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

/-- The half-open cube `[-π, π)^d` in the coordinate model of `ℝ^d`. -/
abbrev latticeFrequencyCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i, t i ∈ Set.Ico (-Real.pi) Real.pi}

-- Proof sketch: unfold `latticeFrequencyCube`.
/-- Membership in `latticeFrequencyCube d` means that every coordinate lies in `[-π, π)`. -/
theorem mem_latticeFrequencyCube_iff {d : ℕ} {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ latticeFrequencyCube d ↔
      ∀ i, t i ∈ Set.Ico (-Real.pi) Real.pi := Iff.rfl

/-- The lattice character on `ℝ^d` factors coordinatewise after
transporting the embedded lattice point to the `Fin d → ℝ` model. -/
lemma latticeCharacter_eq_coordProd {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    Complex.exp (((⟪t, latticeEmbedding z⟫ : ℝ) * Complex.I)) =
      ∏ i, Complex.exp ((((z i : ℝ) * t i) * Complex.I)) := by
  -- Route correction: use the existing `PiLp` coordinate inner-product API directly instead of
  -- adding a custom real-inner normalization lemma.
  -- Proof comment: rewrite the Euclidean inner product as a finite coordinate sum and then turn
  -- the exponential of that sum into the product of the coordinate exponentials.
  have hphase :
      (((⟪t, latticeEmbedding z⟫ : ℝ) : ℂ) * Complex.I) =
        ∑ i : Fin d, ((((z i : ℝ) * t i) : ℂ) * Complex.I) := by
    rw [latticeEmbedding, PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hcoord : ((⟪t i, (z i : ℝ)⟫ : ℝ)) = (z i : ℝ) * t i := by
      -- Proof comment: for real scalars, the coordinate inner product is ordinary multiplication.
      rw [real_inner_eq_re_inner]
      simp [RCLike.inner_apply]
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hcoord
  rw [hphase, Complex.exp_sum]

/-- Multiplying the inverse phase at `x` with the characteristic-function
phase at `y` collapses to the single lattice frequency `y - x`. -/
lemma LatticeFourier.invPhase_mul_phase {d : ℕ} (t : EuclideanSpace ℝ (Fin d))
    (x y : Fin d → ℤ) :
    Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
        Complex.exp (((⟪latticeEmbedding y, t⟫ : ℝ) * Complex.I)) =
      Complex.exp (((⟪t, latticeEmbedding (y - x)⟫ : ℝ) * Complex.I)) := by
  -- Proof comment: rewrite the product of phases as one exponential of a sum, then identify that
  -- sum with the inner product against the lattice difference `y - x`.
  have hsub : latticeEmbedding (y - x) = latticeEmbedding y - latticeEmbedding x := by
    ext i
    simp [latticeEmbedding, sub_eq_add_neg]
  have hinner :
      ((⟪t, latticeEmbedding (y - x)⟫ : ℝ)) =
        ((⟪t, latticeEmbedding y⟫ : ℝ)) - ((⟪t, latticeEmbedding x⟫ : ℝ)) := by
    rw [hsub, inner_sub_right]
  have hcomm : ((⟪latticeEmbedding y, t⟫ : ℝ)) = ((⟪t, latticeEmbedding y⟫ : ℝ)) := by
    simpa using real_inner_comm t (latticeEmbedding y)
  rw [hcomm, ← Complex.exp_add]
  have hphase :
      -((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I) +
          ((⟪t, latticeEmbedding y⟫ : ℝ) * Complex.I) =
        ((((⟪t, latticeEmbedding y⟫ : ℝ)) - ((⟪t, latticeEmbedding x⟫ : ℝ))) : ℂ) *
          Complex.I := by
    ring
  rw [hphase]
  congr 1
  simpa using congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hinner.symm

/-- The one-dimensional lattice character integrates to `2π` at
frequency `0` and to `0` at every nonzero integer frequency. -/
lemma LatticeFourier.integral_Ico_intFrequency (n : ℤ) :
    ∫ s in Set.Ico (-Real.pi) Real.pi,
      Complex.exp ((((n : ℝ) * s) * Complex.I)) ∂volume =
        if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  -- Route correction: keep the proof in interval-integral and `smul` form until
  -- `Real.sin_int_mul_pi` kills the nonzero branch.
  -- Proof comment: first convert the half-open set integral to an interval integral on `[-π, π]`.
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc]
  have hpi : -Real.pi ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  rw [← intervalIntegral.integral_of_le hpi]
  by_cases hn : n = 0
  · -- Proof comment: at frequency `0`, the integrand is constantly `1`.
    subst hn
    rw [ite_eq_left rfl]
    have hzero : ((Real.pi + Real.pi : ℝ) • (1 : ℂ)) = (2 * Real.pi : ℂ) := by
      rw [Algebra.smul_def, map_add, add_mul]
      calc
        (algebraMap ℝ ℂ) Real.pi * 1 + (algebraMap ℝ ℂ) Real.pi * 1
            = (Real.pi : ℂ) + (Real.pi : ℂ) := by simp
        _ = (2 * Real.pi : ℂ) := by ring
    simpa only [Int.cast_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add] using hzero
  · -- Proof comment: for nonzero frequency, rescale to the standard `exp (u I)` integral and then
    -- use the sine evaluation at an integer multiple of `π`.
    have hnr : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn
    have hrescale :
        (∫ s in -Real.pi..Real.pi, Complex.exp ((((n : ℝ) * s) * Complex.I))) =
          (n : ℝ)⁻¹ •
            ∫ u in -(Real.pi * (n : ℝ))..(Real.pi * (n : ℝ)), Complex.exp (u * Complex.I) := by
      calc
        (∫ s in -Real.pi..Real.pi, Complex.exp ((((n : ℝ) * s) * Complex.I))) =
            ∫ s in -Real.pi..Real.pi, Complex.exp (Complex.I * ↑(s * (n : ℝ))) := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards [] with s hs
              simp [mul_comm]
        _ = (n : ℝ)⁻¹ •
              ∫ u in (-Real.pi) * (n : ℝ)..Real.pi * (n : ℝ), Complex.exp (Complex.I * ↑u) := by
              exact
                (intervalIntegral.integral_comp_mul_right
                  (f := fun u : ℝ ↦ Complex.exp (Complex.I * ↑u))
                  (a := -Real.pi) (b := Real.pi) (c := (n : ℝ)) hnr)
        _ = (n : ℝ)⁻¹ •
              ∫ u in -(Real.pi * (n : ℝ))..(Real.pi * (n : ℝ)), Complex.exp (u * Complex.I) := by
              simp [mul_comm]
    have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
      simpa [mul_comm] using Real.sin_int_mul_pi n
    rw [hrescale, ite_eq_right hn, integral_exp_mul_I_eq_sin]
    simp [hsin]

/-- The lattice frequency cube `[-π, π)^d` is measurable. -/
lemma measurableSet_latticeFrequencyCube (d : ℕ) :
    MeasurableSet (latticeFrequencyCube d) := by
  -- Proof comment: the cube is the intersection of the coordinate strips `t i ∈ [-π, π)`.
  unfold latticeFrequencyCube
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i : Fin d ↦
    (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico

/-- The fundamental cube `[-π, π)^d` has volume `(2π)^d`. -/
lemma volume_latticeFrequencyCube (d : ℕ) :
    volume (latticeFrequencyCube d) = ENNReal.ofReal ((2 * Real.pi : ℝ) ^ d) := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let box : Set (Fin d → ℝ) := {u | ∀ i, u i ∈ Set.Ico (-Real.pi) Real.pi}
  have hmap : Measure.map e (volume : Measure (Fin d → ℝ)) = volume := by
    simpa only [e, MeasurableEquiv.coe_toLp] using (PiLp.volume_preserving_toLp (ι := Fin d)).map_eq
  have hcube : MeasurableSet (latticeFrequencyCube d) := measurableSet_latticeFrequencyCube d
  have hbox :
      e ⁻¹' latticeFrequencyCube d = box := by
    ext u
    simp [e, box, latticeFrequencyCube, MeasurableEquiv.coe_toLp]
  have hbox_pi :
      box = Set.univ.pi fun i : Fin d ↦ Set.Ico (-Real.pi) Real.pi := by
    ext u
    simp [box]
  -- Proof comment: transport the Euclidean cube back to the coordinate function model and use the
  -- product formula for volume on rectangles.
  calc
    volume (latticeFrequencyCube d)
        = Measure.map e (volume : Measure (Fin d → ℝ)) (latticeFrequencyCube d) := by
            rw [hmap]
    _ = (volume : Measure (Fin d → ℝ)) box := by
          rw [Measure.map_apply e.measurable hcube, hbox]
    _ = (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) box := by
          rw [MeasureTheory.volume_pi]
    _ = ∏ i : Fin d, (volume : Measure ℝ) (Set.Ico (-Real.pi) Real.pi) := by
          rw [hbox_pi, Measure.pi_pi]
    _ = ENNReal.ofReal ((2 * Real.pi : ℝ) ^ d) := by
          calc
            ∏ i : Fin d, (volume : Measure ℝ) (Set.Ico (-Real.pi) Real.pi)
                = (ENNReal.ofReal (Real.pi + Real.pi)) ^ d := by
                    simp [Real.volume_Ico, Finset.prod_const]
            _ = (ENNReal.ofReal (2 * Real.pi)) ^ d := by
                  rw [two_mul]
            _ = ENNReal.ofReal ((2 * Real.pi : ℝ) ^ d) := by
                  rw [ENNReal.ofReal_pow (by positivity)]

/-- `WithLp.toLp` transports the coordinate cube `[-π, π)^d` to
`latticeFrequencyCube d` without changing the set integral. -/
lemma coordinateIcoIntegralEqLatticeFrequencyCubeIntegral {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x in ({x : Fin d → ℝ | ∀ i, x i ∈ Set.Ico (-Real.pi) Real.pi} : Set (Fin d → ℝ)),
      G (WithLp.toLp 2 x) ∂volume =
        ∫ t in latticeFrequencyCube d, G t ∂volume := by
  let piCube : Set (Fin d → ℝ) :=
    {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ico (-Real.pi) Real.pi}
  have himage : (WithLp.toLp 2) '' piCube = latticeFrequencyCube d := by
    -- Proof comment: in coordinates, `WithLp.toLp` acts as the identity map.
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [piCube, latticeFrequencyCube] using hx
    · intro ht
      refine ⟨fun i ↦ t i, ?_, ?_⟩
      · simpa [piCube, latticeFrequencyCube] using ht
      · ext i
        rfl
  -- Proof comment: move the integral through the measure-preserving coordinate/euclidean
  -- equivalence and then rewrite the image cube.
  calc
    ∫ x in piCube, G (WithLp.toLp 2 x) ∂volume =
        ∫ t in (WithLp.toLp 2) '' piCube, G t ∂volume := by
          symm
          simpa [piCube] using
            (MeasurePreserving.setIntegral_image_emb
              (h₁ := PiLp.volume_preserving_toLp (ι := Fin d))
              (h₂ := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding)
              (g := G) (s := piCube))
    _ = ∫ t in latticeFrequencyCube d, G t ∂volume := by
          rw [himage]

/-- Restricting coordinate volume to the half-open cube gives the
product of the one-dimensional restricted interval volumes. -/
lemma LatticeFourier.restrict_coordinateCube_eq_pi {d : ℕ} :
    ((volume : Measure (Fin d → ℝ)).restrict
      ({u : Fin d → ℝ | ∀ i, u i ∈ Set.Ico (-Real.pi) Real.pi} : Set (Fin d → ℝ))) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) := by
  -- Proof comment: rewrite coordinate volume as a product measure and then restrict the box in one
  -- owner-level step via `restrict_pi_pi`.
  rw [MeasureTheory.volume_pi]
  simpa [Set.pi, Set.ofPred_forall] using
    (Measure.restrict_pi_pi
      (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (s := fun _ : Fin d ↦ Set.Ico (-Real.pi) Real.pi))

/-- The lattice character of frequency `z` is orthogonal on
`[-π, π)^d`, so only the zero frequency survives the cube integral. -/
lemma LatticeFourier.integral_character {d : ℕ} (z : Fin d → ℤ) :
    ∫ t in latticeFrequencyCube d,
      Complex.exp (((⟪t, latticeEmbedding z⟫ : ℝ) * Complex.I)) ∂volume =
        if z = 0 then (((2 * Real.pi : ℝ) ^ d : ℝ) : ℂ) else 0 := by
  -- Route correction: keep the proof in the coordinate product-measure model once the cube has
  -- been transported there, and factor the character with the closed 1D orthogonality lemma.
  rw [← coordinateIcoIntegralEqLatticeFrequencyCubeIntegral
    (d := d)
    (G := fun t : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (((⟪t, latticeEmbedding z⟫ : ℝ) * Complex.I)))]
  -- Proof comment: rewrite the set integral as an integral against the restricted product measure.
  simp_rw [latticeCharacter_eq_coordProd]
  change
    ∫ u, ∏ i, Complex.exp ((((z i : ℝ) * u i) * Complex.I)) ∂
        ((volume : Measure (Fin d → ℝ)).restrict
          ({u : Fin d → ℝ | ∀ i, u i ∈ Set.Ico (-Real.pi) Real.pi} : Set (Fin d → ℝ))) =
      if z = 0 then (((2 * Real.pi : ℝ) ^ d : ℝ) : ℂ) else 0
  rw [LatticeFourier.restrict_coordinateCube_eq_pi]
  have hprod :
      (∫ u : Fin d → ℝ,
          ∏ i, Complex.exp ((((z i : ℝ) * u i) * Complex.I)) ∂
            Measure.pi
              (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi))) =
        ∏ i : Fin d,
          ∫ s, Complex.exp ((((z i : ℝ) * s) * Complex.I))
            ∂((volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) := by
    simpa using
      (MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun i ↦ fun s : ℝ ↦ Complex.exp ((((z i : ℝ) * s) * Complex.I)))
        (μ := fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)))
  rw [hprod]
  have hcoord :
      ∀ i : Fin d,
        ∫ s, Complex.exp ((((z i : ℝ) * s) * Complex.I))
            ∂((volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) =
          if z i = 0 then (2 * Real.pi : ℂ) else 0 := by
    intro i
    simpa using LatticeFourier.integral_Ico_intFrequency (z i)
  simp_rw [hcoord]
  by_cases hz : z = 0
  · -- Proof comment: at zero frequency every coordinate contributes the same `2π` factor.
    subst hz
    simp [Finset.prod_const]
  · -- Proof comment: a nonzero lattice vector has a nonzero coordinate, and that factor vanishes.
    rw [ite_eq_right hz]
    have hzcoord : ∃ i, z i ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      ext i
      exact h i
    obtain ⟨i, hi⟩ := hzcoord
    exact Finset.prod_eq_zero_iff.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
