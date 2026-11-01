module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Nonexpansive

universe u

public section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 6.42: monotonicity of continuous-dual subgradients at values different from bottom. -/
#check (_root_.strongDualSubdifferential_mono :
  ∀ (f : E → EReal) (u v : E) {gᵤ gᵥ : StrongDual ℝ E},
    gᵤ ∈ strongDualSubdifferential f u →
    gᵥ ∈ strongDualSubdifferential f v →
    f u ≠ ⊥ → f v ≠ ⊥ → 0 ≤ (gᵤ - gᵥ) (u - v))

/- Theorem 6.42: firm nonexpansiveness from residual continuous-dual subgradients. -/
#check (_root_.toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive :
  ∀ (f : E → EReal) (x y u v : E),
    toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u →
    toDualMap ℝ E (y - v) ∈ strongDualSubdifferential f v →
    f u ≠ ⊥ → f v ≠ ⊥ →
    inner ℝ (x - y) (u - v) ≥ ‖u - v‖ ^ (2 : ℕ))

/- Theorem 6.42: (a) firm nonexpansiveness of singleton proximal points. -/
#check (_root_.prox_eq_singleton_firmly_nonexpansive :
  ∀ (f : E → EReal) (x y u v : E),
    IsProperExtendedRealFunction f → LowerSemicontinuous f → is_convex_function f →
    prox[f] x = {u} → prox[f] y = {v} →
    inner ℝ (x - y) (u - v) ≥ ‖u - v‖ ^ (2 : ℕ))

/- Theorem 6.42: (b) nonexpansiveness of singleton proximal points. -/
#check (_root_.prox_eq_singleton_nonexpansive :
  ∀ (f : E → EReal) (x y u v : E),
    IsProperExtendedRealFunction f → LowerSemicontinuous f → is_convex_function f →
    prox[f] x = {u} → prox[f] y = {v} → ‖u - v‖ ≤ ‖x - y‖)

end
