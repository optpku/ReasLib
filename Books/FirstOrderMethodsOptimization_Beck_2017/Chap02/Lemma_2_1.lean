module

public import ReasLib.Analysis.Convex.SupportFunction
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9

universe u

open InnerProductSpace (toDualMap)

@[expose] public section

export SupportFunction (support_function_primal support_function_eq_sSup
  support_function_primal_eq_iSup support_function_closed_and_convex
  support_function_lowerSemicontinuous support_function_isConvexFunction)

/-- Textbook notation for the primal-space support function. -/
notation "σ[" C "]" => support_function_primal C

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- support_function_primal: the support function evaluated along the Riesz map. -/
#check (SupportFunction.support_function_primal : Set E → E → EReal)

/- support_function_primal_apply: evaluation of the primal support function. -/
#check (SupportFunction.support_function_primal_apply :
  ∀ (C : Set E) (x : E), σ[C] x = SupportFunction.support_function C (toDualMap ℝ E x))

/-- Evaluating `σ[C]` at `x` is the same as evaluating the chapter owner `support_function C` at
 the dual vector corresponding to `x`. -/
@[simp] theorem support_function_primal_apply (C : Set E) (x : E) :
    σ[C] x = support_function C (toDualMap ℝ E x) :=
  SupportFunction.support_function_primal_apply C x

/- support_function_eq_sSup: the supremum of the inner-product pairings over the set. -/
#check (SupportFunction.support_function_eq_sSup :
  ∀ (C : Set E) (x : E), σ[C] x = sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C))

/- support_function_primal_eq_iSup: the subtype-indexed supremum of dual evaluations. -/
#check (SupportFunction.support_function_primal_eq_iSup :
  ∀ C : Set E, σ[C] = fun x ↦ ⨆ c : C, ((((toDualMap ℝ E c.1) x : ℝ) : EReal)))

/-- Each fixed dual-evaluation slice is lower semicontinuous as an `EReal`-valued function. -/
lemma lowerSemicontinuous_ereal_toDualEval (c : E) :
    LowerSemicontinuous (fun x : E ↦ ((((toDualMap ℝ E c) x : ℝ) : EReal))) :=
  continuous_real_isClosed (toDualMap ℝ E c).continuous

/-- Each fixed dual-evaluation slice has a convex real epigraph. -/
lemma isConvexFunction_ereal_toDualEval (c : E) :
    is_convex_function (fun x : E ↦ ((((toDualMap ℝ E c) x : ℝ) : EReal))) :=
  Function.toEReal_isConvexFunction
    (LinearMap.convexOn (toDualMap ℝ E c).toLinearMap convex_univ)

/- Lemma 2.1: the primal support function is lower semicontinuous and convex.
The conclusion holds for arbitrary sets, including the empty set. -/
#check (SupportFunction.support_function_closed_and_convex :
  ∀ C : Set E, LowerSemicontinuous (σ[C]) ∧ is_convex_function (σ[C]))

/- Lemma 2.1 (1): the primal support function is lower semicontinuous. -/
#check (SupportFunction.support_function_lowerSemicontinuous :
  ∀ C : Set E, LowerSemicontinuous (σ[C]))

/- Lemma 2.1 (2): the primal support function has a convex real epigraph. -/
#check (SupportFunction.support_function_isConvexFunction :
  ∀ C : Set E, is_convex_function (σ[C]))

end
