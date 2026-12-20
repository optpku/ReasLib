/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic convolution on the unit additive circle

For continuous complex-valued functions, convolution on the unit additive
circle can be computed by integrating `f(y) * g(x - y)` over one period.
The result is continuous, and the convolution operation is commutative
and complex bilinear. The module also defines periodic approximations
to the identity by positivity, integral one, and a uniform smallness
condition away from the origin.

## References

* Terence Tao, *Analysis II*, Section 5.4.
-/

public section

namespace ContinuousMap

/-- Integrating `f(y) * g(x - y)` over the real interval `[0, 1]` computes convolution
with respect to volume on the unit additive circle. -/
lemma integral_Icc_mul_sub_eq_convolution
    (f g : C(AddCircle (1 : ℝ), ℂ)) (x : AddCircle (1 : ℝ)) :
    (∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) =
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) x := by
  calc
    (∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ))))
        = ∫ y in Set.Ioc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ))) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    _ = ∫ t : AddCircle (1 : ℝ), f t * g (x - t) := by
          simpa using (AddCircle.integral_preimage 1 0
            (fun z : AddCircle (1 : ℝ) => f z * g (x - z)))
    _ = MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
          (fun t : AddCircle (1 : ℝ) => g t)
          (ContinuousLinearMap.mul ℂ ℂ)
          (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) x :=
        MeasureTheory.convolution_mul.symm

/-- The closed-interval integral defining the convolution of two continuous functions on the
unit additive circle depends continuously on the output point. -/
private lemma continuous_periodicConvolution_integral
    (f g : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous (fun x : AddCircle (1 : ℝ) =>
      ∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) := by
  have hHasCompactSupport :
      HasCompactSupport (fun t : AddCircle (1 : ℝ) => g t) := by
    refine HasCompactSupport.intro isCompact_univ ?_
    intro x hx
    exact (hx (Set.mem_univ x)).elim
  have hConvolutionContinuous :
      Continuous
        (MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
          (fun t : AddCircle (1 : ℝ) => g t)
          (ContinuousLinearMap.mul ℂ ℂ)
          (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ)))) := by
    simpa using
      (hHasCompactSupport.continuous_convolution_right
        (L := (ContinuousLinearMap.mul ℂ ℂ))
        (μ := (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))))
        (hf := f.continuous.locallyIntegrable)
        (hg := g.continuous))
  have hRewrite := funext (integral_Icc_mul_sub_eq_convolution f g)
  rw [hRewrite]
  exact hConvolutionContinuous

/-- The periodic convolution of continuous complex-valued functions on the unit additive circle
is the continuous map given by integrating `f(y) * g(x - y)` over `[0, 1]`, with `y`
viewed as a point on the circle. -/
@[expose] noncomputable def periodicConvolution
    (f g : C(AddCircle (1 : ℝ), ℂ)) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨(fun x : AddCircle (1 : ℝ) =>
      ∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))),
    by exact continuous_periodicConvolution_integral f g⟩

/-- Periodic convolution evaluated at a point is the integral over the closed unit interval. -/
theorem periodicConvolution_apply (f g : C(AddCircle (1 : ℝ), ℂ)) (x : AddCircle (1 : ℝ)) :
    periodicConvolution f g x =
      ∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ))) :=
  rfl

/-- The periodic convolution of two continuous maps on the unit additive circle is continuous. -/
lemma periodicConvolution_continuous
    (f g : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous (periodicConvolution f g) := by
  exact (periodicConvolution f g).continuous

/-- Flipping complex multiplication leaves convolution with respect to unit-circle volume unchanged. -/
private lemma addCircle_convolution_mul_eq_flip
    (F G : AddCircle (1 : ℝ) → ℂ) :
    MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ)
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
    MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ).flip
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
  ext x
  rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with t
  simp

/-- Convolution of complex-valued functions with respect to unit-circle volume is commutative. -/
private lemma addCircle_convolution_mul_comm
    (F G : AddCircle (1 : ℝ) → ℂ) :
    MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ)
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
    MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ)
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
  calc
    MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ)
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ)))
        = MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ).flip
            (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
              simpa using (MeasureTheory.convolution_flip
                (L := (ContinuousLinearMap.mul ℂ ℂ))
                (f := F) (g := G)
                (μ := (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))))).symm
    _ = MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ)
          (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
            exact (addCircle_convolution_mul_eq_flip F G).symm

/-- Periodic convolution of continuous complex-valued functions on the unit additive circle is
commutative. -/
lemma periodicConvolution_comm
    (f g : C(AddCircle (1 : ℝ), ℂ)) :
    periodicConvolution f g = periodicConvolution g f := by
  ext x
  change (∫ y in Set.Icc (0 : ℝ) 1,
      f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) =
    (∫ y in Set.Icc (0 : ℝ) 1,
      g (y : AddCircle (1 : ℝ)) * f (x - (y : AddCircle (1 : ℝ))))
  rw [integral_Icc_mul_sub_eq_convolution,
    integral_Icc_mul_sub_eq_convolution]
  exact congrArg (fun h : AddCircle (1 : ℝ) → ℂ => h x)
    (addCircle_convolution_mul_comm
      (fun t : AddCircle (1 : ℝ) => f t)
      (fun t : AddCircle (1 : ℝ) => g t))

/-- Periodic convolution distributes over addition in either argument. Multiplying its result
by a complex scalar is equivalent to multiplying either input by that scalar. -/
lemma periodicConvolution_bilinearity
    (f g h : C(AddCircle (1 : ℝ), ℂ)) (c : ℂ) :
    periodicConvolution f (g + h) = periodicConvolution f g + periodicConvolution f h ∧
    periodicConvolution (f + g) h = periodicConvolution f h + periodicConvolution g h ∧
    c • periodicConvolution f g = periodicConvolution (c • f) g ∧
    periodicConvolution (c • f) g = periodicConvolution f (c • g) := by
  have hHasCompactSupport :
      ∀ F : AddCircle (1 : ℝ) → ℂ, HasCompactSupport F := by
    intro F
    refine HasCompactSupport.intro isCompact_univ ?_
    intro x hx
    exact (hx (Set.mem_univ x)).elim
  have hConv_f_g :
      MeasureTheory.ConvolutionExists (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    refine (hHasCompactSupport (fun t : AddCircle (1 : ℝ) => g t)).convolutionExists_right
      (L := (ContinuousLinearMap.mul ℂ ℂ)) ?_ ?_
    · exact f.continuous.locallyIntegrable
    · exact g.continuous
  have hConv_f_h :
      MeasureTheory.ConvolutionExists (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => h t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    refine (hHasCompactSupport (fun t : AddCircle (1 : ℝ) => h t)).convolutionExists_right
      (L := (ContinuousLinearMap.mul ℂ ℂ)) ?_ ?_
    · exact f.continuous.locallyIntegrable
    · exact h.continuous
  have hConv_g_h :
      MeasureTheory.ConvolutionExists (fun t : AddCircle (1 : ℝ) => g t)
        (fun t : AddCircle (1 : ℝ) => h t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    refine (hHasCompactSupport (fun t : AddCircle (1 : ℝ) => h t)).convolutionExists_right
      (L := (ContinuousLinearMap.mul ℂ ℂ)) ?_ ?_
    · exact g.continuous.locallyIntegrable
    · exact h.continuous
  have hConvolution_distrib_add_right :
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (⇑g + ⇑h)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) +
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => h t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    exact (MeasureTheory.ConvolutionExists.distrib_add
        (L := (ContinuousLinearMap.mul ℂ ℂ))
        (μ := (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))))
        hConv_f_g hConv_f_h)
  have hConvolution_distrib_add_left :
      MeasureTheory.convolution (⇑f + ⇑g)
        (fun t : AddCircle (1 : ℝ) => h t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => h t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) +
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => g t)
        (fun t : AddCircle (1 : ℝ) => h t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    exact (MeasureTheory.ConvolutionExists.add_distrib
        (L := (ContinuousLinearMap.mul ℂ ℂ))
        (μ := (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))))
        hConv_f_h hConv_g_h)
  have hConvolution_smul_left :
      MeasureTheory.convolution (c • ⇑f)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
      c • MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    exact (MeasureTheory.smul_convolution
        (L := (ContinuousLinearMap.mul ℂ ℂ))
        (μ := (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))))
        (f := (fun t : AddCircle (1 : ℝ) => f t))
        (g := (fun t : AddCircle (1 : ℝ) => g t))
        (y := c))
  have hConvolution_smul_right :
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (c • ⇑g)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
      c • MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    exact (MeasureTheory.convolution_smul
        (L := (ContinuousLinearMap.mul ℂ ℂ))
        (μ := (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))))
        (f := (fun t : AddCircle (1 : ℝ) => f t))
        (g := (fun t : AddCircle (1 : ℝ) => g t))
        (y := c))
  have hConvolution_smul_bridge :
      MeasureTheory.convolution (c • ⇑f)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (c • ⇑g)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
    calc
      MeasureTheory.convolution (c • ⇑f)
          (fun t : AddCircle (1 : ℝ) => g t)
          (ContinuousLinearMap.mul ℂ ℂ)
          (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ)))
          = c • MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
              (fun t : AddCircle (1 : ℝ) => g t)
              (ContinuousLinearMap.mul ℂ ℂ)
              (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) :=
            hConvolution_smul_left
      _ = MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
            (c • ⇑g)
            (ContinuousLinearMap.mul ℂ ℂ)
            (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) :=
          hConvolution_smul_right.symm
  constructor
  · ext x
    change (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * (g + h) (x - (y : AddCircle (1 : ℝ)))) =
      (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) +
      (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * h (x - (y : AddCircle (1 : ℝ))))
    rw [integral_Icc_mul_sub_eq_convolution,
      integral_Icc_mul_sub_eq_convolution,
      integral_Icc_mul_sub_eq_convolution]
    exact congrArg (fun k : AddCircle (1 : ℝ) → ℂ => k x) hConvolution_distrib_add_right
  constructor
  · ext x
    change (∫ y in Set.Icc (0 : ℝ) 1,
        (f + g) (y : AddCircle (1 : ℝ)) * h (x - (y : AddCircle (1 : ℝ)))) =
      (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * h (x - (y : AddCircle (1 : ℝ)))) +
      (∫ y in Set.Icc (0 : ℝ) 1,
        g (y : AddCircle (1 : ℝ)) * h (x - (y : AddCircle (1 : ℝ))))
    rw [integral_Icc_mul_sub_eq_convolution,
      integral_Icc_mul_sub_eq_convolution,
      integral_Icc_mul_sub_eq_convolution]
    exact congrArg (fun k : AddCircle (1 : ℝ) → ℂ => k x) hConvolution_distrib_add_left
  constructor
  · ext x
    change c • (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) =
      (∫ y in Set.Icc (0 : ℝ) 1,
        (c • f) (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ))))
    rw [integral_Icc_mul_sub_eq_convolution,
      integral_Icc_mul_sub_eq_convolution]
    exact congrArg (fun k : AddCircle (1 : ℝ) → ℂ => k x) hConvolution_smul_left.symm
  · ext x
    change (∫ y in Set.Icc (0 : ℝ) 1,
        (c • f) (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) =
      (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * (c • g) (x - (y : AddCircle (1 : ℝ)))
      )
    rw [integral_Icc_mul_sub_eq_convolution,
      integral_Icc_mul_sub_eq_convolution]
    exact congrArg (fun k : AddCircle (1 : ℝ) → ℂ => k x) hConvolution_smul_bridge

/-- Periodic convolution is complex-linear under scalar multiplication in the second argument. -/
lemma periodicConvolution_smul_right
    (f g : C(AddCircle (1 : ℝ), ℂ)) (c : ℂ) :
    periodicConvolution f (c • g) = c • periodicConvolution f g := by
  have hBilinear := periodicConvolution_bilinearity f g g c
  have hLeftSmul : c • periodicConvolution f g = periodicConvolution (c • f) g :=
    hBilinear.2.2.1
  have hBridge : periodicConvolution (c • f) g = periodicConvolution f (c • g) :=
    hBilinear.2.2.2
  calc
    periodicConvolution f (c • g)
        = periodicConvolution (c • f) g := hBridge.symm
    _ = c • periodicConvolution f g := hLeftSmul.symm

end ContinuousMap

/-- A periodic `(ε, δ)` approximation to the identity is a real, nonnegative continuous
function on the unit additive circle with integral one over `[0, 1]`. It has norm less than
`ε` at every real representative `x` with `δ ≤ |x| ≤ 1 - δ`, where `ε > 0` and
`0 < δ < 1/2`. -/
@[expose] def IsPeriodicApproximationToIdentity
    (ε δ : ℝ) (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  0 < ε ∧
  0 < δ ∧
  δ < (1 / 2 : ℝ) ∧
  (∀ x : AddCircle (1 : ℝ), (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
  (∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ))) = (1 : ℂ) ∧
  ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 - δ → ‖f (x : AddCircle (1 : ℝ))‖ < ε

end
