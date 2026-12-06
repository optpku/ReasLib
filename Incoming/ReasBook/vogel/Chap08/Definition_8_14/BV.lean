/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation

/-!
# Functions of bounded variation

On an open Euclidean domain `Ω`, `BV(Ω)` is the subtype of `L¹(Ω)` elements
whose `L¹` norm plus distributional total variation is strictly below `⊤` in
`EReal`. The constructor takes an `L¹(Ω)` element and a finiteness witness,
and the projection recovers the underlying element. The BV norm applies
`EReal.toReal` to that finite sum.
-/

namespace VariationalRegularization

/- vogel | Chap08.Definition_8_14 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Definition_8_14.BV
The bounded-variation space on the canonical `L¹(Ω)` carrier. -/
#check (@_root_.VariationalRegularization.BV :
  ∀ {d : ℕ}, TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) → Type)

#check (@_root_.VariationalRegularization.IsBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → Prop)

#check (@_root_.VariationalRegularization.isBV_iff :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)),
    IsBV f ↔ ((‖f‖ : ℝ) : EReal) + totalVariation f < ⊤)

#check (@_root_.VariationalRegularization.BV.ofLp :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)), IsBV f → BV(Ω))

#check (@_root_.VariationalRegularization.BV.toL1 :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    BV(Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))

#check (@_root_.VariationalRegularization.BV.ofLp_toL1 :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) (hf : IsBV f),
    (BV.ofLp f hf).toL1 = f)

#check (@_root_.VariationalRegularization.BV.isBV_toL1 :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    IsBV u.toL1)

#check (@_root_.VariationalRegularization.instNormBV :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}, Norm (BV(Ω)))

#check (@_root_.VariationalRegularization.BV.norm_def :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    ‖u‖ = (((‖u.toL1‖ : ℝ) : EReal) + totalVariation u.toL1).toReal)

#check (@_root_.VariationalRegularization.BV.norm_add_totalVariation_lt_top :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (u : BV(Ω)),
    ((‖u.toL1‖ : ℝ) : EReal) + totalVariation u.toL1 < ⊤)

end VariationalRegularization
