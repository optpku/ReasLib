/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Approximation

/-!
# Smooth BV approximation in Vogel, Chapter 8

These checks record interior and ambient approximation and the compact-core cutoff.
The two forwarding theorems supply the ambient derivative bounds used by smooth recovery.
-/

public section

noncomputable section

namespace VariationalRegularization

open scoped ContDiff

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.ApproximationBridge
Ambient smooth approximation on a BV extension domain. The constant is
uniform over `u` and the error tolerance. The approximants have compact support
in the whole space, and no zero boundary trace is imposed on `u`.
-/
#check (_root_.VariationalRegularization.BV.exists_smooth_compactSupport_approx :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (ε : ℝ), 0 < ε →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤
          ENNReal.ofReal ε ∧
        (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) ≤ C * ‖u‖)

/- Every `BV(Ω)` element on a finite-measure domain admits a smooth scalar approximation
with compact support inside `Ω` and arbitrarily small `L¹` error on `domainMeasure Ω`.
-/
#check (_root_.VariationalRegularization.BV.exists_smooth_compactSupport_l1_approx :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (u : BV Ω)
    {ε : ℝ}
    (_hε : 0 < ε),
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal ε)

/- Independent `L¹` and derivative budgets with ambient compact support
and a domain-dependent BV norm bound.
-/
#check (_root_.VariationalRegularization.BV.exists_smooth_compactSupport_approx_twoBudgets :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (δ η : ℝ), 0 < δ → 0 < η →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal δ ∧
        (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) ≤ C * ‖u‖ + η)

/- The ambient total variation version uses the smooth derivative identity
after constructing the approximants.
-/
#check (_root_.VariationalRegularization.BV.exists_smooth_compactSupport_approx_tv :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (ε : ℝ), 0 < ε →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ∃ hφ : MeasureTheory.MemLp φ 1
          (domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal ε ∧
        (totalVariation (hφ.toLp φ)).toReal ≤ C * ‖u‖)

/- A compact set inside `Ω` admits a smooth scalar cutoff with support compactly
contained in `Ω`, equal to one on the compact core and taking values in `[0, 1]`.
-/
#check (_root_.SmoothCutoff.exists_compact_contDiff_one_on :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (_hK_compact : IsCompact K)
    (_hK_subset : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      Set.EqOn η 1 K ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1))

namespace BVCompactness

variable {d : ℕ}

/-- Ambient smooth approximation on a BV extension domain. The constant is
uniform over `u` and the error tolerance. The approximants have compact support
in the whole space; no zero boundary trace is imposed on `u`. -/
theorem existsSmoothCompactSupportApprox_of_bv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (ε : ℝ), 0 < ε →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤
          ENNReal.ofReal ε ∧
        (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) ≤ C * ‖u‖ :=
  _root_.VariationalRegularization.BV.exists_smooth_compactSupport_approx

/-- Independent `L¹` and derivative budgets with ambient compact support
and a domain-dependent BV norm bound. -/
theorem existsSmoothCompactSupportApprox_of_bv_twoBudgetsDeriv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (δ η : ℝ), 0 < δ → 0 < η →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal δ ∧
        (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) ≤ C * ‖u‖ + η :=
  _root_.VariationalRegularization.BV.exists_smooth_compactSupport_approx_twoBudgets

end BVCompactness
end VariationalRegularization
