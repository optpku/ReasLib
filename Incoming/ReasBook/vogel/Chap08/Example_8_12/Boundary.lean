/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
Frozen source: optpku/ReasBook@af770e90ea20dc31b794cb6da9b2ccec9c34d929:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/Chap08/Example_8_12/Boundary.lean.
-/

module

public import ReasLib.Geometry.Euclidean.C2Boundary
public import ReasLib.Geometry.Euclidean.C2Boundary.Flux
public import ReasLib.Analysis.Distribution.TotalVariation.Indicator

/-!
# Boundary pairing for indicator data

A regular Euclidean boundary with a specified outward normal gives the signed
indicator pairing, localized admissible witnesses, and surface-area bounds.
-/

open MeasureTheory VariationalRegularization
open scoped ENNReal

/- vogel | Chap08.Example_8_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Example_8_12.Boundary
The indicator pairing is the signed outward flux across the regular frontier. -/
#check (_root_.VariationalRegularization.HasC2BoundaryIn.boundary_pairing :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {f₀ : ℝ}
    {hE_meas : MeasurableSet E}
    {hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤}
    (v : AdmissibleTestField Ω),
    admissibleDivergencePairing
        (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v =
      f₀ *
        ∫ x in frontier E,
          inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))

#check (_root_.VariationalRegularization.C2BoundaryIn :
  ∀ {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))), Type)

#check (_root_.VariationalRegularization.IsOutwardUnitNormalIn :
  ∀ {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (h_boundary : C2BoundaryIn Ω E)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), Prop)

#check (_root_.VariationalRegularization.HasC2BoundaryIn :
  ∀ {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))), Type)

#check (_root_.VariationalRegularization.HasC2BoundaryIn.divergence_integral_eq_boundaryFlux :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    ∫ x in E,
        (∑ i : Fin d, fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω) =
      ∫ x in frontier E,
        inner ℝ (ψ x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))

#check (_root_.VariationalRegularization.HasC2BoundaryIn.existsLocalizedSignedNormalAdmissible :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {f₀ : ℝ}
    {hE_meas : MeasurableSet E}
    {hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E),
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ, ∃ v : AdmissibleTestField Ω,
      Continuous χ ∧
      HasCompactSupport χ ∧
      Set.EqOn χ 1 K ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      admissibleDivergencePairing
          (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v =
        |f₀| *
          ∫ x in frontier E, χ x
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))

#check (_root_.VariationalRegularization.HasC2BoundaryIn.compactFrontierMeasure_le_totalVariationIndicatorConst :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {f₀ : ℝ}
    {hE_meas : MeasurableSet E}
    {hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E),
    ((|f₀| : ℝ) : EReal) *
        ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))
          K : EReal) ≤
      VariationalRegularization.totalVariation
        (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀))

#check (_root_.VariationalRegularization.indicatorConst_pairing_le_surfaceArea :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    {f₀ : ℝ}
    (h_boundary : HasC2BoundaryIn Ω E)
    (hE_meas : MeasurableSet E)
    (hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤)
    (v : AdmissibleTestField Ω),
    (admissibleDivergencePairing
        (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v : EReal) ≤
      ((|f₀| : ℝ) : EReal) *
        ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))
          (frontier E) : EReal))
