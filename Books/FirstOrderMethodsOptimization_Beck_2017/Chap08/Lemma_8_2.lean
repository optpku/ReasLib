module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Optimization.Optimality.DescentDirection

universe u

open scoped Topology

/- Helper for Lemma 8.2: a short ray from an interior point stays inside `effective_domain f`. -/
#check (_root_.exists_smallRightInterval_ray_subset_effectiveDomain :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) {x d : E},
    x ∈ interior (effective_domain f) → d ≠ 0 →
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε → x + t • d ∈ effective_domain f)

/- Helper for Lemma 8.2: a negative directional difference quotient forces strict decrease of the
function value at that step. -/
#check (_root_.lt_of_diffQuotient_neg :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) {x d : E} {t : ℝ},
    f x ≠ ⊥ → f x ≠ ⊤ → 0 < t →
    (f (x + t • d) - f x) / (t : EReal) < 0 → f (x + t • d) < f x)

/- Lemma 8.2: if `f : E → (-∞, ∞]` is represented by an `EReal`-valued function with no `⊥`
values, `x` lies in the interior of `dom(f)`, and `d` is a descent direction of `f` at `x` in
the sense of Definition 8.3, so that the right directional difference quotient has a negative
limit, then `f` strictly decreases along the ray `x + t • d` for all sufficiently small `t > 0`,
and those nearby points remain in `dom(f)`. -/
#check (_root_.exists_strict_decrease_along_descent_direction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x d : E),
    (∀ y, f y ≠ ⊥) → x ∈ interior (effective_domain f) →
    is_descent_direction_at f x d →
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε →
      x + t • d ∈ effective_domain f ∧ f (x + t • d) < f x)

/- Any Chapter 8 descent direction yields the local strict decrease conclusion of Lemma 8.2.
The statement formerly named `exists_strict_decrease_of_is_descent_direction_at` uses the same
canonical theorem. -/
#check (_root_.exists_strict_decrease_along_descent_direction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x d : E),
    (∀ y, f y ≠ ⊥) → x ∈ interior (effective_domain f) →
    is_descent_direction_at f x d →
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε →
      x + t • d ∈ effective_domain f ∧ f (x + t • d) < f x)
