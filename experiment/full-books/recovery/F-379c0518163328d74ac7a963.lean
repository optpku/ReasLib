import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Corollary_6_56
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_379c0518163328d74ac7a963






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/-  Helper for Corollary 6.56: the Moreau quadratic kernel only takes finite real values, so it
never attains `⊥`. -/

lemma recovered_0 (μ : PosReal) : ∀ z : E, ω(μ) z ≠ ⊥ := by
  first
  | exact _root_.moreau_quadratic_kernel_ne_bot
  | exact _root_.moreau_quadratic_kernel_ne_bot (μ := μ)
  | solve | apply _root_.moreau_quadratic_kernel_ne_bot <;> assumption

#print axioms recovered_0
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  Helper for Corollary 6.56: every dual-pairing term in the quadratic conjugand is bounded above
by the quadratic value `ω(1 / μ) y`. -/

lemma recovered_1
    (μ : PosReal) (y : StrongDual ℝ E) (x : E) :
    ((y x : ℝ) : EReal) - ω(μ) x ≤ ω(1 / μ) y := by
  first
  | exact _root_.dual_pairing_sub_moreau_quadratic_le
  | exact _root_.dual_pairing_sub_moreau_quadratic_le (μ := μ) (y := y) (x := x)
  | solve | apply _root_.dual_pairing_sub_moreau_quadratic_le <;> assumption

#print axioms recovered_1

lemma recovered_2
    (μ : PosReal) (y : StrongDual ℝ E) (u : E) (hu : ‖u‖ = 1) :
    (((y (((μ : ℝ) * (y u)) • u) : ℝ) : EReal) - ω(μ) (((μ : ℝ) * (y u)) • u)) =
      ((((μ : ℝ) / 2) * (y u) ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.dual_pairing_sub_moreau_quadratic_eq_scaled_apply
  | exact _root_.dual_pairing_sub_moreau_quadratic_eq_scaled_apply (μ := μ) (y := y) (u := u) (hu := hu)
  | solve | apply _root_.dual_pairing_sub_moreau_quadratic_eq_scaled_apply <;> assumption

#print axioms recovered_2

lemma recovered_3
    (μ : PosReal) (y : StrongDual ℝ E) (r : ℝ)
    (hr_nonneg : 0 ≤ r) (hr_lt : ((2 * r) / (μ : ℝ)) < ‖y‖ ^ (2 : ℕ)) :
    ∃ x : E, (r : EReal) < ((y x : ℝ) : EReal) - ω(μ) x := by
  first
  | exact _root_.strict_lower_bound_lt_conjugand
  | exact _root_.strict_lower_bound_lt_conjugand (μ := μ) (y := y) (r := r) (hr_nonneg := hr_nonneg) (hr_lt := hr_lt)
  | solve | apply _root_.strict_lower_bound_lt_conjugand <;> assumption

#print axioms recovered_3

lemma recovered_4
    (μ : PosReal) (y : StrongDual ℝ E) :
    conjugate_function (ω(μ)) (y : Module.Dual ℝ E) = ω(1 / μ) y := by
  first
  | exact _root_.conjugate_moreau_quadratic_kernel_eq_inv
  | exact _root_.conjugate_moreau_quadratic_kernel_eq_inv (μ := μ) (y := y)
  | solve | apply _root_.conjugate_moreau_quadratic_kernel_eq_inv <;> assumption

#print axioms recovered_4
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Corollary 6.56 is `source-facing` in the chapter's Fenchel-conjugacy/Moreau-envelope domain.
Domain sampling identifies the relevant owner-level declarations already present in the project:
- `conjugate_function` from Definition 4.1, the chapter's `core/canonical` Fenchel-conjugate
  owner, used both on `Module.Dual ℝ E` and on `StrongDual ℝ E` through the canonical coercion;
- `M[μ, f]` and `ω(μ)` from Definition 6.7 for the Moreau envelope and its quadratic kernel;
- `conjugate_function_infimal_convolution_eq_add` from Theorem 4.7 for conjugates of infimal
  convolutions under the primitive hypothesis `∀ x, f x ≠ ⊥`;
- `half_squared_norm_conjugate_eq_half_dualNorm_sq` from Proposition 4.22 for the quadratic
  conjugate formula on `Module.Dual ℝ E`.

Owner choice: the main corollary should stay on the source-facing primal-space surface
`f∗ x`, while the continuous-dual statement is only a companion bridge.

Primitive data: `f`, `μ`, the primal vector `x`, and the non-`⊥` hypothesis on `f`.
Derived API: the continuous-dual reformulation at `y : StrongDual ℝ E`, expressed by the same
owner `conjugate_function` through the canonical coercion `StrongDual ℝ E → Module.Dual ℝ E`. -/
recall conjugate_function
recall conjugate_function_primal
recall moreau_quadratic_kernel

-- Proof sketch: rewrite the source conjugate as the Chapter 4 owner `conjugate_function`
-- evaluated through `f∗`, unfold `M[μ, f]` as `f □ ω(μ)`, apply the
-- owner-level
-- infimal-convolution conjugacy formula using only `hf_ne_bot` and the obvious non-`⊥` property
-- of `ω(μ)` for `μ > 0`, and then identify the quadratic conjugate through the Riesz isometry.
/-  Corollary 6.56: if `f` never takes the value `⊥` and `μ > 0`, then the Fenchel conjugate of
the Moreau envelope, viewed on the primal space through `toDualMap ℝ E`, is the conjugate of `f`
plus the chapter quadratic owner `ω(1 / μ) x`, i.e. `(μ / 2) ‖x‖²`. -/

theorem recovered_5
    (f : E → EReal) (hf_ne_bot : ∀ x, f x ≠ ⊥) (μ : PosReal) (x : E) :
    ((M[μ, f])∗) x = (f∗) x + ω(1 / μ) x := by
  first
  | exact _root_.conjugate_moreau_envelope_eq_add_quadratic
  | exact _root_.conjugate_moreau_envelope_eq_add_quadratic (f := f) (hf_ne_bot := hf_ne_bot) (μ := μ) (x := x)
  | solve | apply _root_.conjugate_moreau_envelope_eq_add_quadratic <;> assumption

#print axioms recovered_5
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Companion `bridge/view` layer: the same identity on the continuous dual is expressed directly
with the canonical owner `conjugate_function`, using the coercion `StrongDual ℝ E → Module.Dual ℝ
E`. The quadratic term should stay on the chapter owner surface `ω(1 / μ)`, now evaluated on
`StrongDual ℝ E`. This is derived API, not the source-facing main statement of the corollary. -/
recall conjugate_function
recall moreau_quadratic_kernel

-- Proof sketch: unfold `M[μ, f]` as `f □ ω(μ)`, apply the owner-level infimal-convolution
-- conjugacy formula at the continuous dual point `y`, and identify the conjugate of `ω(μ)` with
-- the same chapter quadratic owner `ω(1 / μ)` on `StrongDual ℝ E`.
/-  Continuous-dual bridge form of Corollary 6.56: if `f` never takes the value `⊥` and `μ > 0`,
then the Fenchel conjugate of the Moreau envelope on `StrongDual ℝ E` is the conjugate of `f`
plus the chapter quadratic owner `ω(1 / μ) y`. -/

theorem recovered_6
    (f : E → EReal) (hf_ne_bot : ∀ x, f x ≠ ⊥) (μ : PosReal) (y : StrongDual ℝ E) :
    conjugate_function (M[μ, f]) y =
      conjugate_function f y + ω(1 / μ) y := by
  first
  | exact _root_.conjugate_moreau_envelope_strongDual_eq_add_quadratic
  | exact _root_.conjugate_moreau_envelope_strongDual_eq_add_quadratic (f := f) (hf_ne_bot := hf_ne_bot) (μ := μ) (y := y)
  | solve | apply _root_.conjugate_moreau_envelope_strongDual_eq_add_quadratic <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_379c0518163328d74ac7a963
