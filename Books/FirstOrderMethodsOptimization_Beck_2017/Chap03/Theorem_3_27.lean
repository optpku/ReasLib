import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.Convex.Subdifferential.Bounded

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Companion bridge for Theorem 3.27: at a fixed point, bounding every strong-dual subgradient
by `L` is equivalent to placing `∂ₛf(x)` inside the dual closed ball of radius `L`. -/
#check (_root_.strongDualSubdifferential_subset_closedBall_iff_norm_le :
    ∀ (f : E → EReal) (L : NNReal) {x : E},
    ∂ₛf(x) ⊆ closedBall (0 : StrongDual ℝ E) L ↔
      ∀ ⦃g : StrongDual ℝ E⦄, g ∈ ∂ₛf(x) → ‖g‖ ≤ L)

end

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Theorem 3.27: if `f` never takes the value `-∞` on its effective domain and every
subgradient at a point of `X` has norm at most `L`, then the finite-valued restriction
`x ↦ (f x).toReal` is `L`-Lipschitz on `X`. -/
#check (_root_.lipschitzOnWith_toReal_of_subdifferential_norm_le_on :
    ∀ (f : E → EReal) (X : Set E) (L : NNReal)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hf_convex : is_convex_function f)
    (hX_subset : X ⊆ interior (effective_domain f))
    (hbound : ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
      x ∈ X → g ∈ ∂ₛf(x) → ‖g‖ ≤ L),
    LipschitzOnWith L (fun x ↦ (f x).toReal) X)

/- Helper for Theorem 3.27: on an open set, an `L`-Lipschitz bound for `x ↦ (f x).toReal`
restricts to every sufficiently small closed ball around `x`, so every strong-dual subgradient at
`x` lies in the closed dual ball of radius `L`. -/
#check (_root_.strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_open :
    ∀ (f : E → EReal) (X : Set E) (L : NNReal)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hX_open : IsOpen X)
    (hX_subset : X ⊆ effective_domain f)
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) X),
    ∀ ⦃x : E⦄, x ∈ X → ∂ₛf(x) ⊆ closedBall (0 : StrongDual ℝ E) L)

/- Theorem 3.27 (2): if `X` is open, then the finite-valued restriction
`x ↦ (f x).toReal` is `L`-Lipschitz on `X` if and only if every subgradient at a point of `X` has
norm at most `L`, provided `f` never takes the value `-∞` on its effective domain and
`X ⊆ effective_domain f`. -/
#check (_root_.lipschitzOnWith_toReal_iff_subdifferential_norm_le_on_of_isOpen :
    ∀ (f : E → EReal) (X : Set E) (L : NNReal)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hf_convex : is_convex_function f)
    (hX_open : IsOpen X) (hX_subset : X ⊆ effective_domain f),
    LipschitzOnWith L (fun x ↦ (f x).toReal) X ↔
      ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
        x ∈ X → g ∈ ∂ₛf(x) → ‖g‖ ≤ L)

end
