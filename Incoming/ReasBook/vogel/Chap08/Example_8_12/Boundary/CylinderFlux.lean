/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.MeasureTheory.Integral.ProductDivergence

/-!
# Product-cylinder flux

The declarations below record the product divergence and the half-space and
cylinder flux formulas.
-/

public section

noncomputable section

open MeasureTheory Set

#check (_root_.MeasureTheory.divProd :
  ∀ {n : ℕ},
    (EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ) →
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ)

#check (_root_.MeasureTheory.integral_divProd_halfSpace :
  ∀ {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ},
    ContDiff ℝ 1 F → HasCompactSupport F →
    (∫ q in (univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Iic (0 : ℝ),
      _root_.MeasureTheory.divProd F q) = ∫ z, (F (z, 0)).2)

/- vogel | Chap08.Example_8_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Example_8_12.Boundary.CylinderFlux
Source: ReasBook at af770e90ea20dc31b794cb6da9b2ccec9c34d929.
-/
#check (_root_.MeasureTheory.integral_divProd_cylinder :
  ∀ {n : ℕ} {R : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ},
    ContDiff ℝ 1 F → HasCompactSupport F →
    (tsupport F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R) R) →
    (∫ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R) 0,
      _root_.MeasureTheory.divProd F q) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, (F (z, 0)).2)

#check (_root_.MeasureTheory.integral_divProd_cylinder_of_tsupport_subset_interior :
  ∀ {n : ℕ} {R : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ},
    ContDiff ℝ 1 F → HasCompactSupport F →
    (tsupport F ⊆ interior
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R) R)) →
    (∫ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R) 0,
      _root_.MeasureTheory.divProd F q) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, (F (z, 0)).2)

namespace VariationalRegularization.CylinderFlux

/-- Product-coordinate divergence, with the last coordinate singled out. -/
abbrev divProd {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  _root_.MeasureTheory.divProd F q

/-- The divergence integral over the lower cylinder equals the top flux for a
continuously differentiable field compactly supported in the full cylinder. -/
theorem integral_divProd_cylinder {n : ℕ} {R : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R) R) :
    (∫ q in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R) 0,
      divProd F q) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, (F (z, 0)).2 :=
  _root_.MeasureTheory.integral_divProd_cylinder hF hc hs

end VariationalRegularization.CylinderFlux
