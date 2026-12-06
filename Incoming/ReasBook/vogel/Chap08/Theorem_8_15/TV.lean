/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Seminorm

/-!
# The total-variation seminorm on `BV(Ω)`

Distributional total variation on `L¹(Ω)` restricts to a real-valued functional on
`BV(Ω)` via `EReal.toReal`. Subadditivity and absolute homogeneity give a seminorm
whose evaluation recovers this functional.
-/

public section

namespace VariationalRegularization

namespace BV

/- The real-valued restriction of distributional total variation to `BV(Ω)`. -/
#check (_root_.VariationalRegularization.BV.totalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    BV(Ω) → ℝ)

/- The defining formula in terms of the underlying `L¹(Ω)` function. -/
#check (_root_.VariationalRegularization.BV.totalVariation_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    u.totalVariation = (_root_.VariationalRegularization.totalVariation u.toL1).toReal)

/- Subadditivity of the real-valued restriction. -/
#check (_root_.VariationalRegularization.BV.totalVariation_toReal_add_le :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u v : BV(Ω)),
    totalVariation (u + v) ≤ totalVariation u + totalVariation v)

/-- The restricted Chapter 8 total-variation functional is subadditive on `BV(Ω)`. -/
theorem totalVariation_add_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u v : BV(Ω)) :
    totalVariation (u + v) ≤ totalVariation u + totalVariation v :=
  _root_.VariationalRegularization.BV.totalVariation_toReal_add_le u v

/- Absolute homogeneity under real scalar multiplication. -/
#check (_root_.VariationalRegularization.BV.totalVariation_smul :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (a : ℝ) (u : BV(Ω)),
    totalVariation (a • u) = ‖a‖ * totalVariation u)

/- vogel | Chap08.Theorem_8_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_15.TV
The canonical seminorm induced by the restricted total variation.
-/
#check (_root_.VariationalRegularization.BV.tvSeminorm :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    Seminorm ℝ (BV(Ω)))

/- Evaluating the seminorm recovers the real-valued total variation. -/
#check (_root_.VariationalRegularization.BV.tvSeminorm_apply :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    tvSeminorm u = totalVariation u)

end BV

end VariationalRegularization
