module

public import ReasLib.Analysis.Optimization.Proximal
public import ReasLib.Optimization.Proximal.Basic

universe u

variable {E : Type u} [NormedAddCommGroup E]

/- Definition 6.1: the proximal objective of an extended-real-valued function. -/
#check (proximal_objective : (E → EReal) → E → E → EReal)

/- Definition 6.1: evaluating the proximal objective gives its defining formula. -/
#check (proximal_objective_apply : ∀ (f : E → EReal) (x u : E),
  proximal_objective f x u = f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal))

/- Definition 6.1: the proximal mapping is the set of global minimizers of the proximal objective. -/
#check (prox : (E → EReal) → E → Set E)

/- Definition 6.1: membership in the proximal mapping is global minimality. -/
#check (mem_proximal_mapping_iff : ∀ {f : E → EReal} {x u : E},
  u ∈ prox[f] x ↔ IsMinOn (proximal_objective f x) Set.univ u)

/- Definition 6.1: positive affine transformations of proximal objectives preserve minimizers. -/
#check (prox_eq_of_proximal_objective_eq_pos_mul_add_const :
  ∀ {f g : E → EReal} {x y : E} {a c : ℝ}, 0 < a →
    (∀ u : E, proximal_objective f x u =
      ((a : ℝ) : EReal) * proximal_objective g y u + (c : EReal)) →
    prox[f] x = prox[g] y)

/- Definition 6.1: adding a finite real constant preserves the proximal mapping. -/
#check (prox_add_const : ∀ (f : E → EReal) (c : ℝ),
  prox[fun y : E ↦ f y + (c : EReal)] = prox[f])
