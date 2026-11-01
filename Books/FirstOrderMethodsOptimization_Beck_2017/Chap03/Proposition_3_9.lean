import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual

universe u

section

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Continuous-dual subgradient membership restricted to the effective domain. -/
#check (_root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain :
  ∀ (f : E → EReal) (x : E) (g : StrongDual ℝ E),
    g ∈ ∂ₛf(x) ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f,
          f y ≥ f x + (((g : Module.Dual ℝ E) (y - x) : ℝ) : EReal))

/- Continuous-dual subgradients are preserved by annihilators of the effective-domain direction. -/
#check (_root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction :
  ∀ (f : E → EReal) (x : E) {g v : StrongDual ℝ E},
    g ∈ ∂ₛf(x) →
    (∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
      ((v : Module.Dual ℝ E) w : ℝ) = 0) →
    ∀ β : ℝ, g + β • v ∈ ∂ₛf(x))

/- A continuous-dual affine line with a nonzero evaluation direction is unbounded. -/
#check (_root_.not_isBounded_range_add_smul_of_eval_ne_zero :
  ∀ {g v : StrongDual ℝ E} {z : E}, v z ≠ 0 →
    ¬ IsBounded (Set.range fun β : ℝ => g + β • v))

variable [FiniteDimensional ℝ E]

/- A strict dimension drop supplies a nonzero continuous annihilator. -/
#check (_root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt :
  ∀ (f : E → EReal),
    Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
      Module.finrank ℝ E →
    ∃ z : E, ∃ v : StrongDual ℝ E,
      v z ≠ 0 ∧
        ∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
          ((v : Module.Dual ℝ E) w : ℝ) = 0)

/- The hypothesis `x ∈ subdifferential_domain f` is necessary: outside the algebraic
subdifferential domain, the continuous-dual subdifferential is empty and hence bounded.
Finite dimensionality converts an algebraic subgradient into a continuous one. -/

/- Proposition 3.9: if the affine span of the effective domain has direction-space dimension
strictly smaller than the ambient space, every point of the algebraic subdifferential domain
has an unbounded continuous-dual subdifferential. -/
#check (_root_.subdifferential_unbounded_of_dim_lt :
  ∀ (f : E → EReal) (x : E),
    Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
      Module.finrank ℝ E →
    x ∈ subdifferential_domain f → ¬ IsBounded (∂ₛ f(x)))

end
