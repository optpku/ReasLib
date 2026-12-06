/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.Analysis.Distribution.BoundedVariation.Approximation

/-!
# Smooth BV recovery in Vogel, Chapter 8

The checks record ambient recovery sequences, approximation with independent error
budgets, and convergence in measure from reciprocal `L¹` error on the domain.
-/

public section
noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff
namespace VariationalRegularization

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.ApproximationRecovery
Ambient smooth recovery with one extension constant, uniform in the BV function and
the approximation index. The derivative bound is on ambient volume, and the
approximants may have support meeting `∂Ω`.
-/
#check (_root_.VariationalRegularization.BV.exists_smooth_compactSupport_recovery_seq :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BV Ω,
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
        ∀ n : ℕ,
          ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧
          eLpNorm (fun x ↦ u.toL1 x - φ n x) 1 (domainMeasure Ω) ≤
            ENNReal.ofReal (1 / (n + 1 : ℝ)) ∧
          (∫ x, ‖fderiv ℝ (φ n) x‖ ∂volume) ≤ C * ‖u‖)

/- The independent budgets follow directly from single-tolerance ambient approximation. -/
#check (_root_.VariationalRegularization.BV.exists_smooth_compactSupport_approx_twoBudgets :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (δ η : ℝ), 0 < δ → 0 < η →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal δ ∧
        (∫ x, ‖fderiv ℝ φ x‖ ∂volume) ≤ C * ‖u‖ + η)

/- Reciprocal `L¹` error on `Ω` gives convergence in measure for smooth approximants. -/
#check (_root_.VariationalRegularization.BV.tendstoInMeasure_of_reciprocal_l1Error :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : BV Ω) (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (φ n))
    (herr : ∀ n, eLpNorm (fun x ↦ u.toL1 x - φ n x) 1 (domainMeasure Ω) ≤
      ENNReal.ofReal (1 / (n + 1 : ℝ))),
    TendstoInMeasure (domainMeasure Ω) φ atTop u.toL1)

namespace BVCompactness
variable {d : ℕ}

/-- Ambient smooth recovery with one extension constant, uniform in the BV
function and in the approximation index. The derivative bound is on ambient
volume; the approximants are not required to vanish near `∂Ω`. -/
theorem existsSmoothCompactSupportRecoverySeq_of_bv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BV Ω,
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
        ∀ n : ℕ,
          ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧
          eLpNorm (fun x ↦ u.toL1 x - φ n x) 1 (domainMeasure Ω) ≤
            ENNReal.ofReal (1 / (n + 1 : ℝ)) ∧
          (∫ x, ‖fderiv ℝ (φ n) x‖ ∂volume) ≤ C * ‖u‖ :=
  _root_.VariationalRegularization.BV.exists_smooth_compactSupport_recovery_seq

/-- The reciprocal `L¹` error budget implies convergence in measure on `Ω`.
This transfer uses no support condition at the boundary. -/
lemma recoverySeq_tendstoInMeasure
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : BV Ω) (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (φ n))
    (herr : ∀ n, eLpNorm (fun x ↦ u.toL1 x - φ n x) 1 (domainMeasure Ω) ≤
      ENNReal.ofReal (1 / (n + 1 : ℝ))) :
    TendstoInMeasure (domainMeasure Ω) φ atTop u.toL1 :=
  _root_.VariationalRegularization.BV.tendstoInMeasure_of_reciprocal_l1Error u φ hs herr

end BVCompactness
end VariationalRegularization
