/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Restricted

/- vogel | Chap08.Definition_8_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Definition_8_4.Conjugate
Definition 8.4 (2). The conjugate functional of `φ` on `C` is
`y ↦ sSup ((fun x ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) '' C)`. -/
#check (@_root_.ConvexAnalysis.conjugateFunctional :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (φ : E → ℝ), E → EReal)

/- The defining supremum formula for the conjugate functional. -/
#check (@_root_.ConvexAnalysis.conjugateFunctional_def :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (φ : E → ℝ) (y : E),
    ConvexAnalysis.conjugateFunctional C φ y =
      sSup ((fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) '' C))

/- On `Set.univ`, the conjugate functional is the supremum over all `x`. -/
#check (@_root_.ConvexAnalysis.conjugateFunctional_univ_eq_sSup_range :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (y : E),
    ConvexAnalysis.conjugateFunctional Set.univ φ y =
      sSup (Set.range fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)))

/- Definition 8.4 (1). The conjugate set `conjugateSet C φ` is the set of
`y` where the conjugate functional is strictly below positive infinity. -/
#check (@_root_.ConvexAnalysis.conjugateSet :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (φ : E → ℝ), Set E)

/- Membership in the conjugate set is equivalent to the conjugate value being
strictly below positive infinity. -/
#check (@_root_.ConvexAnalysis.mem_conjugateSet_iff :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (φ : E → ℝ) (y : E),
    y ∈ ConvexAnalysis.conjugateSet C φ ↔ ConvexAnalysis.conjugateFunctional C φ y < ⊤)

public section

noncomputable section

namespace VariationalRegularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The restricted conjugate of `φ` takes `y` to the extended-real supremum of
`inner ℝ x y - φ x` over `x ∈ C`. -/
@[expose]
abbrev conjugateFunctional (C : Set E) (φ : E → ℝ) : E → EReal :=
  ConvexAnalysis.conjugateFunctional C φ

end VariationalRegularization
