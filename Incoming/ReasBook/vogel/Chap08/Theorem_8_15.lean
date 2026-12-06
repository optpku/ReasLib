/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Complete
public import ReasLib.Analysis.Distribution.BoundedVariation.Seminorm

/-!
Theorem 8.15.

This source-facing bridge file re-exports the canonical declarations for the
normed-space, Banach-space, and total-variation-seminorm structures on
`BV(Ω)`.
-/

/- Theorem 8.15 (1). The Chapter 8 bounded-variation space `BV(Ω)` carries its canonical normed
real vector-space structure. -/
#check (@_root_.VariationalRegularization.instNormedAddCommGroupBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    NormedAddCommGroup (BV(Ω)))

#check (@_root_.VariationalRegularization.instNormedSpaceBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    NormedSpace ℝ (BV(Ω)))

/- vogel | Chap08.Theorem_8_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_15
Theorem 8.15 (2). The Chapter 8 bounded-variation space `BV(Ω)` is complete for its canonical
BV norm. -/
#check (@_root_.VariationalRegularization.BV.completeSpace :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    CompleteSpace (BV(Ω)))

/- The canonical `CompleteSpace` instance for the Chapter 8 bounded-variation space `BV(Ω)`. -/
#check (@_root_.VariationalRegularization.BV.instCompleteSpace :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    CompleteSpace (BV(Ω)))

/- Theorem 8.15 (3). The restricted Chapter 8 total variation on `BV(Ω)` is packaged as a real
seminorm, with the source-facing subadditivity and homogeneity companions exposed directly. -/
#check (@_root_.VariationalRegularization.BV.totalVariation :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}, BV(Ω) → ℝ)

#check (@_root_.VariationalRegularization.BV.totalVariation_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    u.totalVariation = (_root_.VariationalRegularization.totalVariation u.toL1).toReal)

#check (@_root_.VariationalRegularization.BV.totalVariation_toReal_add_le :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u v : BV(Ω)),
    (u + v).totalVariation ≤ u.totalVariation + v.totalVariation)

#check (@_root_.VariationalRegularization.BV.totalVariation_smul :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (a : ℝ) (u : BV(Ω)),
    (a • u).totalVariation = ‖a‖ * u.totalVariation)

#check (@_root_.VariationalRegularization.BV.tvSeminorm :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}, Seminorm ℝ (BV(Ω)))

#check (@_root_.VariationalRegularization.BV.tvSeminorm_apply :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    _root_.VariationalRegularization.BV.tvSeminorm u = u.totalVariation)
