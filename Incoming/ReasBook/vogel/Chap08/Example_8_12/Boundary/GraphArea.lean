/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Convex.Measure
public import ReasLib.Analysis.InnerProductSpace.GraphJacobian
public import ReasLib.MeasureTheory.Measure.LocalComparison
public import ReasLib.MeasureTheory.Measure.Hausdorff
public import ReasLib.MeasureTheory.Function.AreaFormula

/-!
# Graph area in Vogel's inverse problems

The graph Jacobian determines the area density of the parameterization. The compact convex
formula extends the interior identity across the null frontier.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

universe u

#check (_root_.ContinuousLinearMap.norm_le_of_graph_coordinates :
  ∀ {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (_ : ∀ v j, A v (i.succAbove j) = v j) (v : EuclideanSpace ℝ (Fin n)),
    ‖v‖ ≤ ‖A v‖)

#check (_root_.ContinuousLinearMap.normDet_sq_of_graph_coordinates :
  ∀ {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (_ : ∀ v j, A v (i.succAbove j) = v j),
    A.normDet ^ 2 = 1 + ∑ j : Fin n, (A (EuclideanSpace.single j 1) i) ^ 2)

#check (_root_.ContinuousLinearMap.normDet_eq_normal_ratio :
  ∀ {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (N : EuclideanSpace ℝ (Fin (n + 1))) (σ : ℝ)
    (_ : ∀ v j, A v (i.succAbove j) = v j)
    (_ : ∀ j, N (i.succAbove j) + N i * A (EuclideanSpace.single j 1) i = 0)
    (_ : σ ^ 2 = 1) (_ : 0 < σ * N i),
    A.normDet = ‖N‖ / (σ * N i))

#check (_root_.MeasureTheory.Measure.le_of_locally_le :
  ∀ {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X)
    (_ : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ t, MeasurableSet t → t ⊆ U → μ t ≤ ν t),
    μ ≤ ν)

#check (_root_.MeasureTheory.euclideanHausdorffMeasure_image_le_of_dist_le :
  ∀ {n m : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    (_ : InjOn g s)
    (_ : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ K * ‖g x - g y‖),
    Measure.euclideanHausdorffMeasure n (f '' s) ≤
      (K : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n (g '' s))

#check (_root_.ApproximatesLinearOn.euclideanHausdorffMeasure_image_bounds :
  ∀ {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ≥0}
    (_ : (δ : ℝ) < 1) (_ : InjOn f s)
    (_ : ∀ v, ‖v‖ ≤ ‖A v‖) (_ : ApproximatesLinearOn f A s δ),
    Measure.euclideanHausdorffMeasure n (f '' s) ≤
        ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ n * ENNReal.ofReal A.normDet * volume s ∧
      ENNReal.ofReal A.normDet * volume s ≤
        (((1 - δ)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n *
          Measure.euclideanHausdorffMeasure n (f '' s))

#check (_root_.MeasureTheory.comap_area_eq_withDensity :
  ∀ {n m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (_ : IsOpen S)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (_ : InjOn f S) (_ : ContinuousOn f S) (_ : ContinuousOn w S)
    (_ : ∀ x ∈ S, 0 < w x)
    (_ : ∀ x ∈ S, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (_ : ∀ x ∈ S, ∀ v, ‖v‖ ≤ ‖fderiv ℝ f x v‖)
    (_ : ∀ x ∈ S, (fderiv ℝ f x).normDet = w x),
    Measure.comap (fun x : S ↦ f x) (Measure.euclideanHausdorffMeasure n) =
      (Measure.comap ((↑) : S → EuclideanSpace ℝ (Fin n)) volume).withDensity
        (fun x : S ↦ ENNReal.ofReal (w x)))

#check (_root_.MeasureTheory.image_area_eq_lintegral :
  ∀ {n m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (_ : IsOpen S)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (_ : InjOn f S) (_ : ContinuousOn f S) (_ : ContinuousOn w S)
    (_ : ∀ x ∈ S, 0 < w x)
    (_ : ∀ x ∈ S, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (_ : ∀ x ∈ S, ∀ v, ‖v‖ ≤ ‖fderiv ℝ f x v‖)
    (_ : ∀ x ∈ S, (fderiv ℝ f x).normDet = w x)
    {t : Set (EuclideanSpace ℝ (Fin n))} (_ : MeasurableSet t) (_ : t ⊆ S),
    Measure.euclideanHausdorffMeasure n (f '' t) =
      ∫⁻ x in t, ENNReal.ofReal (w x) ∂volume)

#check (_root_.LipschitzOnWith.euclideanHausdorffMeasure_image_eq_zero_of_volume_eq_zero :
  ∀ {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    (_ : LipschitzOnWith K f s) (_ : volume s = 0),
    Measure.euclideanHausdorffMeasure n (f '' s) = 0)

/- vogel | Chap08.Example_8_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Example_8_12.Boundary.GraphArea -/
#check (_root_.MeasureTheory.map_withDensity_area_of_compact_convex :
  ∀ {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (_ : IsCompact C) (_ : Convex ℝ C)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (_ : InjOn f C) (_ : ContinuousOn f C) (_ : LipschitzOnWith K f C)
    (_ : ContinuousOn w (interior C)) (_ : ∀ x ∈ interior C, 0 < w x)
    (_ : ∀ x ∈ interior C, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (_ : ∀ x ∈ interior C, ∀ v, ‖v‖ ≤ ‖fderiv ℝ f x v‖)
    (_ : ∀ x ∈ interior C, (fderiv ℝ f x).normDet = w x),
    Measure.map f ((volume.restrict C).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
      (Measure.euclideanHausdorffMeasure n).restrict (f '' C))

namespace VariationalRegularization.GraphArea

/-- The horizontal identity in a graph derivative makes it expanding. -/
theorem graph_derivative_expands {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (hcoord : ∀ v j, A v (i.succAbove j) = v j) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ‖A v‖ :=
  _root_.ContinuousLinearMap.norm_le_of_graph_coordinates A i hcoord v

/-- Express the graph Jacobian using a nonzero normal coordinate. -/
theorem normDet_eq_normal_ratio {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (N : EuclideanSpace ℝ (Fin (n + 1))) (σ : ℝ)
    (hcoord : ∀ v j, A v (i.succAbove j) = v j)
    (htangent : ∀ j, N (i.succAbove j) + N i * A (EuclideanSpace.single j 1) i = 0)
    (hσ : σ ^ 2 = 1) (hpos : 0 < σ * N i) :
    A.normDet = ‖N‖ / (σ * N i) :=
  _root_.ContinuousLinearMap.normDet_eq_normal_ratio A i N σ hcoord htangent hσ hpos

/-- The compact convex area formula expresses the pushforward of the Jacobian-weighted
volume as Euclidean Hausdorff measure restricted to the image. -/
theorem map_withDensity_area_of_compact_convex {n m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hconv : Convex ℝ C)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hf : InjOn f C) (hfc : ContinuousOn f C) (hlip : LipschitzOnWith K f C)
    (hw : ContinuousOn w (interior C)) (hwpos : ∀ x ∈ interior C, 0 < w x)
    (hderiv : ∀ x ∈ interior C, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hexpand : ∀ x ∈ interior C, ∀ v, ‖v‖ ≤ ‖fderiv ℝ f x v‖)
    (hnorm : ∀ x ∈ interior C, (fderiv ℝ f x).normDet = w x) :
    Measure.map f ((volume.restrict C).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
      (Measure.euclideanHausdorffMeasure n).restrict (f '' C) :=
  _root_.MeasureTheory.map_withDensity_area_of_compact_convex hC hconv hf hfc hlip hw hwpos hderiv hexpand hnorm

end VariationalRegularization.GraphArea
