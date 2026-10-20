module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
public import ReasLib.Analysis.Optimization.RadialProximal

universe u

#check (existsNonnegativeEffectiveDomainPoint :
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∃ s : ℝ, 0 ≤ s ∧ s ∈ effective_domain g)

#check (scalarProx_nonneg :
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∀ {a t : ℝ}, t ∈ prox[g] a → 0 ≤ t)

#check (scalarObjective_le_radialObjective :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∀ (x u : E), proximal_objective g ‖x‖ ‖u‖ ≤ proximal_objective (g ∘ norm) x u)

#check (proximalObjective_radialLift_eq_scalar :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∀ {x : E}, x ≠ 0 → ∀ {t : ℝ}, 0 ≤ t →
      proximal_objective (g ∘ norm) x ((t / ‖x‖) • x) = proximal_objective g ‖x‖ t)

open scoped Classical in
/- Theorem 6.18: the proximal mapping of a norm composition is determined by the scalar
proximal mapping, with separate formulas at the origin and away from the origin. -/
#check (prox_norm_composition_eq_piecewise :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∀ (x : E), prox[g ∘ norm] x =
      if x = 0 then {u : E | ‖u‖ ∈ prox[g] 0}
      else (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[g] ‖x‖)

#check (prox_norm_composition_at_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    prox[g ∘ norm] (0 : E) = {u : E | ‖u‖ ∈ prox[g] 0})

#check (mem_prox_norm_composition_at_zero_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∀ {u : E}, u ∈ prox[g ∘ norm] (0 : E) ↔ ‖u‖ ∈ prox[g] 0)

#check (prox_norm_composition_of_ne_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∀ {x : E}, x ≠ 0 →
      prox[g ∘ norm] x = (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[g] ‖x‖)

#check (mem_prox_norm_composition_of_ne_zero_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
  ∀ (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
    (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
    (hdom : ∀ t : ℝ, t < 0 → g t = ⊤),
    ∀ {x u : E}, x ≠ 0 →
      (u ∈ prox[g ∘ norm] x ↔ ∃ t : ℝ, t ∈ prox[g] ‖x‖ ∧ (t / ‖x‖) • x = u))

