/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation.BoundedSets

/-!
# BV-bounded sets

A subset of `L¹(Ω)` is BV-bounded when the quantity
`‖f‖_{L¹(Ω)} + TV(f)` has a uniform real upper bound on the set.
-/

namespace VariationalRegularization

/- vogel | Chap08.Prop_8_22 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Prop_8_22.BVBounded
BV-boundedness is a property of a set in the ambient `L¹(Ω)` space.
-/
#check (@_root_.VariationalRegularization.IsBVBounded :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))), Prop)

#check (@_root_.VariationalRegularization.IsBVBounded.norm_add_totalVariation_le :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))}
    (hS : IsBVBounded S),
    ∃ C : ℝ, ∀ ⦃f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)⦄, f ∈ S →
      ((‖f‖ : ℝ) : EReal) + totalVariation f ≤ (C : EReal))

#check (@_root_.VariationalRegularization.IsBVBounded.mono :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {S T : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))}
    (hT : IsBVBounded T) (hST : S ⊆ T), IsBVBounded S)

end VariationalRegularization
