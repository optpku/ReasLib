/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/NumberTheory/FunctionField.lean
-/

module

public import Mathlib.NumberTheory.FunctionField

/-! # Function fields -/

@[expose] public section

open IntermediateField algebraAdjoinAdjoin

/-- In a function field `K` over `F`, any element `y ∈ K` that is transcendental over `F`
gives a singleton transcendence basis of `K/F`: the constant family `_ ↦ y` indexed by a
unique type is algebraically independent and `K` is algebraic over `F(y)`. -/
theorem Transcendental.isTranscendenceBasis
    {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]
    {y : K} (hy : Transcendental F y) [Unique ι] :
    IsTranscendenceBasis F (fun _ : ι ↦ y) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨?_, ?_⟩
  · exact algebraicIndependent_unique_type_iff.mpr hy
  · have := FunctionField.finiteDimensional_of_adjoin_transcendental hy
    rw [Set.range_const]
    exact .trans _ F⟮y⟯ _
