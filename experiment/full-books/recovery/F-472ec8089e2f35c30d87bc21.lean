import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_472ec8089e2f35c30d87bc21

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

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f g : E → EReal)

/- Lemma 13.5 is a `bridge/view` item in the Chapter 13 generalized conditional-gradient domain.
Domain sampling of the surrounding owner APIs shows:
- `generalized_conditional_gradient_norm` from `Text_13_2` as the Chapter 13 owner of `S(x)`;
- `generalized_conditional_gradient_gap_objective_apply` from `Text_13_2` for the affine gap
  expansion;
- `gradient` / `∇` from mathlib as the core owner of the gradient on real Hilbert spaces;
- `conjugate_function_primal` and the notation `g∗` from `Definition_4_1` as the Chapter 4 owner
  of the Fenchel conjugate.

The primitive data here is only `f`, `g`, and `x : E`. The affine-plus-conjugate expression is
derived API, so the statement should use the existing owners directly rather than the redundant
`effective_domain f` wrapper. -/

local notation "f₀" => fun y ↦ EReal.toReal (f y)

/-  Helper for Lemma 13.5: the generalized conditional-gradient gap integrand splits into the
`x`-dependent affine term and the residual conjugate integrand. -/

private lemma recovered_0
    (x p : E) :
    ((inner ℝ (∇ f₀ x) (x - p) : ℝ) : EReal) + g x - g p =
      (((inner ℝ (∇ f₀ x) x : ℝ) : EReal) + g x) +
        (((inner ℝ (-∇ f₀ x) p : ℝ) : EReal) - g p) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.gap_integrand_eq_affine_add_conjugate")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.gap_integrand_eq_affine_add_conjugate") (x := x) (p := p)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.gap_integrand_eq_affine_add_conjugate") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    (x : E) :
    Set.range (fun p ↦ ((inner ℝ (∇ f₀ x) (x - p) : ℝ) : EReal) + g x - g p) =
      (fun z : EReal ↦ (((inner ℝ (∇ f₀ x) x : ℝ) : EReal) + g x) + z) ''
        Set.range (fun p ↦ ((inner ℝ (-∇ f₀ x) p : ℝ) : EReal) - g p) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.generalized_conditional_gradient_gap_range_eq_affine_shift")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.generalized_conditional_gradient_gap_range_eq_affine_shift") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.generalized_conditional_gradient_gap_range_eq_affine_shift") <;> assumption

#print axioms recovered_1

private lemma recovered_2 (c : EReal) (s : Set EReal) :
    sSup ((fun z : EReal ↦ c + z) '' s) = c + sSup s := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.ereal_sSup_affine_shift")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.ereal_sSup_affine_shift") (c := c) (s := s)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_5.0.ereal_sSup_affine_shift") <;> assumption

#print axioms recovered_2

theorem recovered_3
    (x : E) :
    S[f₀, g](x) =
      ((inner ℝ (∇ f₀ x) x : ℝ) : EReal) +
        g x +
          (g∗) (-∇ f₀ x) := by
  first
  | exact _root_.generalized_conditional_gradient_norm_eq_inner_add_value_add_conjugate
  | exact _root_.generalized_conditional_gradient_norm_eq_inner_add_value_add_conjugate (x := x)
  | solve | apply _root_.generalized_conditional_gradient_norm_eq_inner_add_value_add_conjugate <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_472ec8089e2f35c30d87bc21
