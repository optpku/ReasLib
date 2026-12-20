/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import ReasLib.Analysis.Fourier.Lattice
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus coordinates for lattice Fourier analysis

On a finite product of unit circles, the normalized product Haar measure
is the measure for Fourier coefficient integrals. A centered chart picks
representatives in `(-1/2, 1/2]^d`, where rescaling by `2π` identifies
the negative-frequency torus character with the lattice Fourier kernel.
The rescaled integral carries the factor `(2π)⁻ᵈ`, and either half-open
convention for the rescaled cube gives the same set almost everywhere.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Pointwise RealInnerProductSpace

noncomputable section

/-- The product of the normalized Haar probability measures on a finite product of unit circles.
This is the measure used by the torus Fourier basis and coefficient integrals. -/
noncomputable abbrev UnitAddTorus.haarProbability (ι : Type*) [Fintype ι] :
    Measure (UnitAddTorus ι) :=
  Measure.pi (fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))

namespace LatticeFourier

/-- The coordinate half-open cube `(-1 / 2, 1 / 2]^d`. -/
abbrev unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}

/-- The coordinate half-open cube `(-1 / 2, 1 / 2]^d` is measurable. -/
lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  unfold unitCube
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i : Fin d ↦
    (continuous_apply i).measurable measurableSet_Ioc

/-- The coordinate cube `(-π, π]^d`. -/
abbrev piCubeIoc (d : ℕ) : Set (Fin d → ℝ) :=
  {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-Real.pi) Real.pi}

/-- The coordinate cube `[-π, π)^d`. -/
abbrev piCubeIco (d : ℕ) : Set (Fin d → ℝ) :=
  {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ico (-Real.pi) Real.pi}

/-- The torus chart is taken over the coordinate cube
`(-1 / 2, 1 / 2]^d`. -/
abbrev centeredChartBase (d : ℕ) : Fin d → ℝ := fun _ ↦ -(1 / 2 : ℝ)

/-- The centered torus chart takes coordinate representatives in `(-1 / 2, 1 / 2]^d`
and rescales them by `2π` to give Euclidean frequency coordinates. -/
abbrev rescaledTorusChart (d : ℕ) :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun u ↦
    (2 * Real.pi) •
      WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (centeredChartBase d) u).1)

/-- The rescaled torus chart is measurable. -/
lemma measurable_rescaledTorusChart {d : ℕ} :
    Measurable (rescaledTorusChart d) := by
  -- Proof comment: the torus chart, subtype projection, `WithLp.toLp`, and scalar multiplication
  -- are all measurable, so the composite is measurable by `fun_prop`.
  fun_prop

/-- On `(-1 / 2, 1 / 2]^d`, the torus chart returns the original
coordinate vector. -/
lemma centeredChart_apply_of_mem {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ unitCube d) :
    (UnitAddTorus.measurableEquivPiIoc (centeredChartBase d)
      (fun i ↦ (y i : UnitAddCircle))).1 = y := by
  ext i
  simpa [UnitAddTorus.coe_measurableEquivPiIoc_apply, centeredChartBase] using
    congrArg Subtype.val
      (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (hy i))

/-- On `(-1 / 2, 1 / 2]^d`, the rescaled torus chart is just scalar
multiplication by `2π`. -/
lemma rescaledTorusChart_apply_of_mem {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ unitCube d) :
    rescaledTorusChart d (fun i ↦ (y i : UnitAddCircle)) =
      (2 * Real.pi) • WithLp.toLp 2 y := by
  rw [rescaledTorusChart, centeredChart_apply_of_mem hy]

/-- The torus monomial at frequency `-x` matches the lattice Fourier
kernel after rescaling the torus coordinates by `2π`. -/
lemma mFourier_neg_apply_coe {d : ℕ} (x : Fin d → ℤ) (y : Fin d → ℝ) :
    UnitAddTorus.mFourier (-x) (fun i ↦ (y i : UnitAddCircle)) =
      Complex.exp (-((⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding x⟫ : ℝ) * Complex.I)) := by
  calc
    UnitAddTorus.mFourier (-x) (fun i ↦ (y i : UnitAddCircle))
        = ∏ i : Fin d,
            Complex.exp
              ((((((-x i : ℤ) : ℝ)) * (((2 * Real.pi) • WithLp.toLp 2 y) i)) * Complex.I)) := by
            -- Proof comment: rewrite the torus monomial coordinatewise on the standard real
            -- representatives of `UnitAddCircle`.
            simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
            refine Finset.prod_congr rfl ?_
            intro i hi
            rw [fourier_coe_apply]
            congr 1
            simp [smul_eq_mul]
            ring_nf
    _ = Complex.exp (((⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding (-x)⟫ : ℝ) *
          Complex.I)) := by
          -- Proof comment: the product form is exactly the coordinate factorization of the lattice
          -- character at frequency `-x`.
          symm
          simpa using latticeCharacter_eq_coordProd ((2 * Real.pi) • WithLp.toLp 2 y) (-x)
    _ = Complex.exp (-((⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding x⟫ : ℝ) *
          Complex.I)) := by
          -- Proof comment: replacing `-x` by `x` inserts the global minus sign in the phase.
          have hneg : latticeEmbedding (-x) = -(latticeEmbedding x) := by
            ext i
            simp [latticeEmbedding]
          have hinner :
              (⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding (-x)⟫ : ℝ) =
                -((⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding x⟫ : ℝ)) := by
            rw [hneg, inner_neg_right]
          simp [hinner]

/-- Rescaling the coordinate box `(-1 / 2, 1 / 2]^d` by `2π`
produces the Jacobian factor `((2π)^d)⁻¹` and the box `(-π, π]^d`. -/
lemma integral_unitCube_comp_two_pi_smul {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : (Fin d → ℝ) → E) :
    ∫ x in unitCube d,
      G ((2 * Real.pi) • x) ∂volume =
        (((2 * Real.pi : ℝ) ^ d)⁻¹) •
          ∫ x in piCubeIoc d,
            G x ∂volume := by
  have hpos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hunit : unitCube d = Set.univ.pi (fun _ : Fin d ↦
      Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :=
    Set.ext fun _ ↦ Set.mem_univ_pi.symm
  have hpi : piCubeIoc d = Set.univ.pi (fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi) :=
    Set.ext fun _ ↦ Set.mem_univ_pi.symm
  have hlo : (2 * Real.pi) * (-(1 / 2 : ℝ)) = -Real.pi := by ring
  have hhi : (2 * Real.pi) * (-(1 / 2 : ℝ) + 1) = Real.pi := by ring
  have hscale : (2 * Real.pi : ℝ) • unitCube d = piCubeIoc d := by
    rw [hunit, hpi, Set.smul_set_univ_pi]
    have hinterval : (2 * Real.pi : ℝ) • Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) =
        Set.Ioc (-Real.pi) Real.pi := by
      rw [LinearOrderedField.smul_Ioc hpos, hlo, hhi]
    exact congrArg (fun s : Set ℝ ↦ Set.univ.pi (fun _ : Fin d ↦ s)) hinterval
  simpa only [Module.finrank_fin_fun, hscale] using
    (Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (Fin d → ℝ))) G (unitCube d) hpos)

/-- The product boxes `(-π, π]^d` and `[-π, π)^d` differ only on a
coordinate boundary of volume zero. -/
lemma piCubeIoc_ae_eq_piCubeIco (d : ℕ) :
    piCubeIoc d =ᵐ[(volume : Measure (Fin d → ℝ))] piCubeIco d := by
  let μ : Fin d → Measure ℝ := fun _ ↦ volume
  have hIoc :
      piCubeIoc d =ᵐ[Measure.pi μ] Set.Icc (fun _ : Fin d ↦ -Real.pi)
        (fun _ ↦ Real.pi) := by
    simpa [piCubeIoc, μ, Set.pi, Set.mem_ofPred_eq, Set.Icc, Pi.le_def] using
      (Measure.univ_pi_Ioc_ae_eq_Icc
        (μ := μ) (f := fun _ : Fin d ↦ -Real.pi) (g := fun _ ↦ Real.pi))
  have hIco :
      piCubeIco d =ᵐ[Measure.pi μ] Set.Icc (fun _ : Fin d ↦ -Real.pi)
        (fun _ ↦ Real.pi) := by
    simpa [piCubeIco, μ, Set.pi, Set.mem_ofPred_eq, Set.Icc, Pi.le_def] using
      (Measure.univ_pi_Ico_ae_eq_Icc
        (μ := μ) (f := fun _ : Fin d ↦ -Real.pi) (g := fun _ ↦ Real.pi))
  -- Proof comment: both half-open boxes agree almost everywhere with the same closed cube.
  simpa [μ, MeasureTheory.volume_pi] using hIoc.trans hIco.symm

end LatticeFourier
