module

public import ReasLib.Analysis.Convex.Conjugate.Proper
public import ReasLib.Optimization.Proximal.Moreau

import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1

noncomputable section

universe u

open scoped Pointwise

/- Helper for Theorem 6.45: the primal-space Fenchel conjugate of a proper convex function is
again proper. -/
#check (conjugate_function_primal_proper_of_proper_convex :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f), IsProperExtendedRealFunction (f∗))

/- Helper for Theorem 6.45: if `u` is the proximal point of the scaled function `λ f` at `x`,
then the proximal point of its conjugate is the residual `x - u`. -/
#check (prox_scaled_function_conjugate_eq_singleton_residual :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : {r : ℝ // 0 < r}) (x u : E)
    (hprox : prox[((lam : EReal) • f)] x = {u}),
    prox[(((lam : EReal) • f)∗)] x = {x - u})

/- Theorem 6.45: extended Moreau decomposition. On a proper real inner product space, for a
proper closed convex function `f` and a positive scalar `λ`, encoded by `lam : PosReal`, the
pointwise sum of the proximal set of `λ f` at `x` and `λ` times the
proximal set of `f^* / λ` at `x / λ` is the singleton `{x}`. -/
#check (prox_scaled_conjugate_sum_eq_singleton :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : {r : ℝ // 0 < r}) (x : E),
    prox[((lam : EReal) • f)] x +
      (lam : ℝ) • prox[fun y ↦ (f∗) y / (lam : EReal)] ((lam : ℝ)⁻¹ • x) = {x})
