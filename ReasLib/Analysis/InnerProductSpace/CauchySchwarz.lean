module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

universe u v

open scoped InnerProductSpace

private theorem eq_zero_or_exists_smul_iff_not_linearIndependent_pair
    {𝕜 : Type u} {E : Type v} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (x y : E) :
    (x = 0 ∨ ∃ c : 𝕜, y = c • x) ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  constructor
  · intro hxy hlin
    rcases hxy with rfl | ⟨c, rfl⟩
    · exact (hlin.ne_zero 0) rfl
    · by_cases hx : x = 0
      · exact (hlin.ne_zero 0) hx
      · rw [LinearIndependent.pair_iff' hx] at hlin
        exact hlin c rfl
  · intro hdep
    by_cases hx : x = 0
    · exact Or.inl hx
    · rw [LinearIndependent.pair_iff' hx, not_forall] at hdep
      rcases hdep with ⟨c, hc⟩
      exact Or.inr ⟨c, (not_ne_iff.mp hc).symm⟩

/-- In a normed inner product space over an `RCLike` scalar field, equality in the
Cauchy–Schwarz inequality for `x` and `y` holds exactly when the indexed pair
`![x, y]` is linearly dependent. -/
public theorem norm_inner_eq_norm_iff_not_linearIndependent_pair
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (x y : E) :
    ‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖ ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  calc
    ‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖ ↔ x = 0 ∨ ∃ c : 𝕜, y = c • x := by
      simpa using (norm_inner_eq_norm_tfae 𝕜 x y).out 1 3
    _ ↔ ¬ LinearIndependent 𝕜 ![x, y] :=
      eq_zero_or_exists_smul_iff_not_linearIndependent_pair x y
