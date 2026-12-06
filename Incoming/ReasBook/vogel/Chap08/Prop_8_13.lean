/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import ReasLib.Analysis.Distribution.AdmissiblePairing
public import ReasLib.Analysis.Distribution.TotalVariation.Sobolev
public import ReasLib.Analysis.Sobolev.W11
public import ReasLib.MeasureTheory.Measure.EuclideanDomain

/-!
Proposition 8.13.

The source theorem is a statement about the canonical domain-local Sobolev
surface `W¹,¹(Ω)`: for `f : W¹,¹(Ω)`, the Chapter 8 total variation of the
underlying `L¹(Ω)` function agrees with the integral of the norm of the weak
gradient.
-/

public section

namespace VariationalRegularization

/- vogel | Chap08.Prop_8_13 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Prop_8_13 -/
#check (@_root_.VariationalRegularization.W11.totalVariation_eq_integral_norm :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (f : W¹,¹(Ω)),
    totalVariation f.toL1 = ((∫ x, ‖f.weakGradient x‖ ∂domainMeasure Ω : ℝ) : EReal))

variable {d : ℕ}

/-- A compact subset of `Ω` leaves an arbitrarily small tail for a nonnegative integrable density. -/
theorem existsCompactSubset_tailIntegral_lt
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : MeasureTheory.Integrable h (domainMeasure Ω))
    (h_nonneg : ∀ x, 0 ≤ h x)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsCompact K ∧
      ∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), h x ∂domainMeasure Ω < ε :=
  _root_.VariationalRegularization.exists_compact_tail_integral_lt hInt h_nonneg hε

/-- The signed inner product with an admissible test field is integrable for an integrable field. -/
theorem integrableNegInner_of_admissible
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgInt : MeasureTheory.Integrable g (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Integrable
      (fun x ↦ -inner ℝ (g x) (v.toTestFunction x))
      (domainMeasure Ω) :=
  _root_.VariationalRegularization.integrable_neg_inner_of_admissible hgInt v

/-- The real total variation of a Sobolev function is the integral of its weak-gradient norm. -/
theorem totalVariation_toReal_eq_integral_norm_of_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W¹,¹(Ω)) :
    (totalVariation f.toL1).toReal = ∫ x, ‖f.weakGradient x‖ ∂domainMeasure Ω :=
  _root_.VariationalRegularization.W11.totalVariation_toReal_eq_integral_norm f

end VariationalRegularization
