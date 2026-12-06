/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Monotonicity

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- `GradientMonotoneOn J C` is the Hilbert-space monotonicity condition
`0 ≤ inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂)` for all `f₁, f₂ ∈ C`. -/
#check (_root_.GradientMonotoneOn : (H → ℝ) → Set H → Prop)

/- vogel | Chap02.Theorem_2_39 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_39.Monotonicity
Specification lemma for `GradientMonotoneOn`. -/
#check (_root_.gradientMonotoneOn_iff : ∀ (J : H → ℝ) (C : Set H),
    _root_.GradientMonotoneOn J C ↔
      ∀ ⦃f₁ f₂ : H⦄, f₁ ∈ C → f₂ ∈ C →
        0 ≤ inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂))

/- `GradientStrictMonotoneOn J C` is the strict Hilbert-space monotonicity condition
`0 < inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂)` for distinct
`f₁, f₂ ∈ C`. -/
#check (_root_.GradientStrictMonotoneOn : (H → ℝ) → Set H → Prop)

/- Specification lemma for `GradientStrictMonotoneOn`. -/
#check (_root_.gradientStrictMonotoneOn_iff : ∀ (J : H → ℝ) (C : Set H),
    _root_.GradientStrictMonotoneOn J C ↔
      ∀ ⦃f₁ f₂ : H⦄, f₁ ∈ C → f₂ ∈ C → f₁ ≠ f₂ →
        0 < inner ℝ (gradient J f₁ - gradient J f₂) (f₁ - f₂))
