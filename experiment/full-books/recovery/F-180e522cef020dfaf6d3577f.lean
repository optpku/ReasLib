import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_18
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_180e522cef020dfaf6d3577f





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] Classical.propDecidable

/- Theorem 6.18 is `source-facing` in the Chapter 6 proximal-operator API. Domain sampling against
the owner `prox[...]` from Definition 6.1, the scalar properness owner
`IsProperExtendedRealFunction` from Definition 2.5, and the chapter's norm-radial examples shows
that the public statement should stay on the canonical proximal owner, with the scalar-to-radial
passage recorded only as a `bridge/view`.

The primitive data are the scalar profile `g`, its canonical properness owner `hproper`, the
negative-ray bridge `hdom`, and the base point `x`. The nonnegative `≠ ⊥` branch and the finite
witness on `[0, ∞)` are derived from `hproper` together with `hdom`, so they should not remain as
parallel primitive hypotheses. -/

-- Proof sketch: for fixed `x`, write the proximal objective for `u ↦ g ‖u‖` in polar form using
-- `r = ‖u‖`. Expanding `‖u - x‖²` shows that, for each fixed radius `r`, minimizing over the
-- sphere `‖u‖ = r` is equivalent to maximizing `⟪u, x⟫`; by Cauchy-Schwarz, this forces the
-- unique optimizer `u = (r / ‖x‖) • x` when `x ≠ 0`, while for `x = 0` every vector of radius
-- `r` is optimal. The scalar objective is exactly the proximal objective of `g` at `‖x‖`. The
-- properness rules out the degenerate `⊥` and everywhere-`⊤` branches, while `hdom` forces the
-- effective-domain witness to lie on `[0, ∞)` and excludes negative radii from the minimizing
-- scalar profile.
section NormComposition

variable [Nontrivial E]
variable (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
variable (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
variable (hdom : ∀ t : ℝ, t < 0 → g t = ⊤)

include hproper hclosed hconvex hdom

/-  Helper for Theorem 6.18: properness together with the negative-ray domain restriction
provides a finite scalar comparison point on `[0, ∞)`. -/

lemma recovered_0 :
    ∃ s : ℝ, 0 ≤ s ∧ s ∈ effective_domain g := by
  first
  | exact _root_.existsNonnegativeEffectiveDomainPoint
  | solve | apply _root_.existsNonnegativeEffectiveDomainPoint <;> assumption

#print axioms recovered_0

lemma recovered_1 {a t : ℝ} (ht : t ∈ prox[g] a) : 0 ≤ t := by
  first
  | exact _root_.scalarProx_nonneg
  | exact _root_.scalarProx_nonneg (a := a) (t := t) (ht := ht)
  | solve | apply _root_.scalarProx_nonneg <;> assumption

#print axioms recovered_1

lemma recovered_2 (x u : E) :
    proximal_objective g ‖x‖ ‖u‖ ≤ proximal_objective (g ∘ norm) x u := by
  first
  | exact _root_.scalarObjective_le_radialObjective
  | exact _root_.scalarObjective_le_radialObjective (x := x) (u := u)
  | solve | apply _root_.scalarObjective_le_radialObjective <;> assumption

#print axioms recovered_2

lemma recovered_3
    {x : E} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    proximal_objective (g ∘ norm) x ((t / ‖x‖) • x) = proximal_objective g ‖x‖ t := by
  first
  | exact _root_.proximalObjective_radialLift_eq_scalar
  | exact _root_.proximalObjective_radialLift_eq_scalar (x := x) (hx := hx) (t := t) (ht := ht)
  | solve | apply _root_.proximalObjective_radialLift_eq_scalar <;> assumption

#print axioms recovered_3

theorem recovered_4
    (x : E) :
    prox[g ∘ norm] x =
      if x = 0 then
        {u : E | ‖u‖ ∈ prox[g] 0}
      else
        (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[g] ‖x‖ := by
  first
  | exact _root_.prox_norm_composition_eq_piecewise
  | exact _root_.prox_norm_composition_eq_piecewise (x := x)
  | solve | apply _root_.prox_norm_composition_eq_piecewise <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    : prox[g ∘ norm] (0 : E) = {u : E | ‖u‖ ∈ prox[g] 0} := by
  first
  | exact _root_.prox_norm_composition_at_zero
  | solve | apply _root_.prox_norm_composition_at_zero <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 {u : E} :
    u ∈ prox[g ∘ norm] (0 : E) ↔ ‖u‖ ∈ prox[g] 0 := by
  first
  | exact _root_.mem_prox_norm_composition_at_zero_iff
  | exact _root_.mem_prox_norm_composition_at_zero_iff (u := u)
  | solve | apply _root_.mem_prox_norm_composition_at_zero_iff <;> assumption

#print axioms recovered_6

theorem recovered_7
    {x : E} (hx : x ≠ 0) :
    prox[g ∘ norm] x = (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[g] ‖x‖ := by
  first
  | exact _root_.prox_norm_composition_of_ne_zero
  | exact _root_.prox_norm_composition_of_ne_zero (x := x) (hx := hx)
  | solve | apply _root_.prox_norm_composition_of_ne_zero <;> assumption

#print axioms recovered_7

theorem recovered_8
    {x u : E} (hx : x ≠ 0) :
    u ∈ prox[g ∘ norm] x ↔ ∃ t : ℝ, t ∈ prox[g] ‖x‖ ∧ (t / ‖x‖) • x = u := by
  first
  | exact _root_.mem_prox_norm_composition_of_ne_zero_iff
  | exact _root_.mem_prox_norm_composition_of_ne_zero_iff (x := x) (u := u) (hx := hx)
  | solve | apply _root_.mem_prox_norm_composition_of_ne_zero_iff <;> assumption

#print axioms recovered_8
omit hproper hclosed hconvex hdom

end NormComposition

end


end


end Recovery_F_180e522cef020dfaf6d3577f
