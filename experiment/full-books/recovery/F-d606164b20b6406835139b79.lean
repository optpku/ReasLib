import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_23
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d606164b20b6406835139b79

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Set

/- `prompt_add/` is absent in this workspace, so the statement design is sampled directly from the
nearby Chapter 5 and Chapter 13 owners. The primary domain is strong convexity. The sampled owner
abstractions are:

- mathlib's function-side owner `StrongConvexOn`;
- Chapter 5's smoothness owner `is_l_smooth_on`;
- Chapter 13's primitive set-side owner `Set.StrongConvex`, with the source-facing wrapper
  `Set.StronglyConvexWith` adding only positivity and nonemptiness.

Accordingly, the first theorem below remains `source-facing`, while the second is a `bridge/view`
statement derived from the owner projection rather than a parallel local copy of the same
mathematics. -/

-- Proof sketch: combine strong convexity of `g` with the sublevel assumptions `g x, g y ≤ α` to
-- show that the chord point has function value at most
-- `α - (σ_g / 2) t (1 - t) ‖x - y‖²`. Use nonnegativity and smoothness of `g` to bound the norm
-- of the derivative at the chord point by `sqrt (2 L_g g(...))`, then apply the smoothness upper
-- estimate to any point in the prescribed closed ball and use concavity of `sqrt` to conclude
-- that the whole ball stays inside the `α`-sublevel set.
/-  Strong convexity controls the value of `g` at the chord point of two points in the
`α`-sublevel set. -/

lemma recovered_0
    (g : E → ℝ) (α : ℝ) (σg : ℝ) (hg_strong : StrongConvexOn univ σg g)
    {x y : E} (hx : g x ≤ α) (hy : g y ≤ α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g (t • x + (1 - t) • y) ≤
      α - (σg / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.sublevel_chord_value_le
  | exact _root_.sublevel_chord_value_le (g := g) (α := α) (σg := σg) (hg_strong := hg_strong) (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply _root_.sublevel_chord_value_le <;> assumption

#print axioms recovered_0

lemma recovered_1
    {g : E → ℝ} {Lg : NNReal} (hg_smooth : is_l_smooth_on g univ Lg) (x y : E) :
    g y ≤ g x + fderiv ℝ g x (y - x) + ((Lg : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.is_l_smooth_on_upper_quadratic_univ
  | exact _root_.is_l_smooth_on_upper_quadratic_univ (g := g) (Lg := Lg) (hg_smooth := hg_smooth) (x := x) (y := y)
  | solve | apply _root_.is_l_smooth_on_upper_quadratic_univ <;> assumption

#print axioms recovered_1

private lemma recovered_2 (t : ℝ) : Real.sign t * t = |t| := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_23.0.real_sign_mul_eq_abs")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_23.0.real_sign_mul_eq_abs") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Theorem_13_23.0.real_sign_mul_eq_abs") <;> assumption

#print axioms recovered_2

lemma recovered_3
    (a : E →L[ℝ] ℝ) {r : ℝ} (hr : r < ‖a‖) :
    ∃ v : E, ‖v‖ < 1 ∧ r < a v := by
  first
  | exact _root_.exists_norm_lt_one_lt_apply_of_lt_opNorm_real
  | exact _root_.exists_norm_lt_one_lt_apply_of_lt_opNorm_real (a := a) (r := r) (hr := hr)
  | solve | apply _root_.exists_norm_lt_one_lt_apply_of_lt_opNorm_real <;> assumption

#print axioms recovered_3

lemma recovered_4
    {g : E → ℝ} {Lg : NNReal}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hLg : 0 < (Lg : ℝ))
    (hg_smooth : is_l_smooth_on g univ Lg) (x : E) :
    ‖fderiv ℝ g x‖ ≤ Real.sqrt (2 * (Lg : ℝ) * g x) := by
  first
  | exact _root_.norm_fderiv_le_sqrt_two_mul_value
  | exact _root_.norm_fderiv_le_sqrt_two_mul_value (g := g) (Lg := Lg) (hg_nonneg := hg_nonneg) (hLg := hLg) (hg_smooth := hg_smooth) (x := x)
  | solve | apply _root_.norm_fderiv_le_sqrt_two_mul_value <;> assumption

#print axioms recovered_4

lemma recovered_5
    (α : ℝ) (Lg : NNReal) (σg t r : ℝ) (hα : 0 < α) (hLg : 0 < (Lg : ℝ)) :
    ((((σg / Real.sqrt (2 * α * (Lg : ℝ))) / 2) * t * (1 - t) * r) *
        Real.sqrt ((Lg : ℝ) / 2)) =
      (((σg / 2) * t * (1 - t) * r) / (2 * Real.sqrt α)) := by
  first
  | exact _root_.radius_correction_eq_beta_div_two_sqrt_alpha
  | exact _root_.radius_correction_eq_beta_div_two_sqrt_alpha (α := α) (Lg := Lg) (σg := σg) (t := t) (r := r) (hα := hα) (hLg := hLg)
  | solve | apply _root_.radius_correction_eq_beta_div_two_sqrt_alpha <;> assumption

#print axioms recovered_5

lemma recovered_6
    (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) :
    (Real.sqrt (α - β) + β / (2 * Real.sqrt α)) ^ (2 : ℕ) ≤ α := by
  first
  | exact _root_.sqrt_sub_add_beta_div_two_sqrt_alpha_sq_le_alpha
  | exact _root_.sqrt_sub_add_beta_div_two_sqrt_alpha_sq_le_alpha (α := α) (β := β) (hα := hα) (hβ := hβ) (hβα := hβα)
  | solve | apply _root_.sqrt_sub_add_beta_div_two_sqrt_alpha_sq_le_alpha <;> assumption

#print axioms recovered_6

theorem recovered_7
    (g : E → ℝ) (α : ℝ) (Lg : NNReal) (σg : ℝ) (hα : 0 < α) (hLg : 0 < (Lg : ℝ))
    (hσg : 0 < σg) (hsublevel_nonempty : (g ⁻¹' Iic α).Nonempty)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_smooth : is_l_smooth_on g univ Lg)
    (hg_strong : StrongConvexOn univ σg g) :
    Set.StronglyConvexWith (g ⁻¹' Iic α) (σg / Real.sqrt (2 * α * (Lg : ℝ))) := by
  first
  | exact _root_.sublevelSet_stronglyConvexWith
  | exact _root_.sublevelSet_stronglyConvexWith (g := g) (α := α) (Lg := Lg) (σg := σg) (hα := hα) (hLg := hLg) (hσg := hσg) (hsublevel_nonempty := hsublevel_nonempty) (hg_nonneg := hg_nonneg) (hg_smooth := hg_smooth) (hg_strong := hg_strong)
  | solve | apply _root_.sublevelSet_stronglyConvexWith <;> assumption

#print axioms recovered_7

theorem recovered_8
    (g : E → ℝ) (α : ℝ) (Lg : NNReal) (σg : ℝ) (hσg : 0 < σg)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_smooth : is_l_smooth_on g univ Lg)
    (hg_strong : StrongConvexOn univ σg g) :
    Set.StrongConvex (g ⁻¹' Iic α) (σg / Real.sqrt (2 * α * (Lg : ℝ))) := by
  first
  | exact _root_.sublevelSet_strongConvex_of_nonnegative_isLSmoothOn_of_strongConvexOn
  | exact _root_.sublevelSet_strongConvex_of_nonnegative_isLSmoothOn_of_strongConvexOn (g := g) (α := α) (Lg := Lg) (σg := σg) (hσg := hσg) (hg_nonneg := hg_nonneg) (hg_smooth := hg_smooth) (hg_strong := hg_strong)
  | solve | apply _root_.sublevelSet_strongConvex_of_nonnegative_isLSmoothOn_of_strongConvexOn <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_d606164b20b6406835139b79
