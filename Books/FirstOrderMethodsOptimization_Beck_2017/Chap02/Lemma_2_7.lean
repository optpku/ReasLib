module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Instances.EReal.Lemmas
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
public import ReasLib.Analysis.Convex.SupportFunction

@[expose] public section

universe u

open InnerProductSpace (toDualMap)

/- Helper for Lemma 2.7: the primal-space support function obtained by evaluating the chapter
owner `support_function` along the Riesz map `toDualMap`. -/
#check (SupportFunction.support_function_primal :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → E → EReal)

/- Helper for Lemma 2.7: evaluating `σ[C]` at `x` is the same as evaluating
`support_function C` at the dual vector corresponding to `x`. -/
#check (SupportFunction.support_function_primal_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (x : E),
    SupportFunction.support_function_primal C x =
      SupportFunction.support_function C (toDualMap ℝ E x))

/- Helper for Lemma 2.7: the primal support function equals the supremum of the inner-product
pairings over the underlying set. -/
#check (SupportFunction.support_function_eq_sSup :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (x : E),
    SupportFunction.support_function_primal C x =
      sSup ((fun c : E ↦ (inner ℝ x c : EReal)) '' C))

/- Lemma 2.7 (1): replacing a set by its topological closure does not change its primal-space
support function `σ[A]`. -/
#check (SupportFunction.support_function_eq_support_function_closure :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E),
    SupportFunction.support_function_primal A =
      SupportFunction.support_function_primal (closure A))

/- Pointwise rewriting companion for `support_function_eq_support_function_closure`. -/
#check (SupportFunction.support_function_closure_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E) (x : E),
    SupportFunction.support_function_primal (closure A) x =
      SupportFunction.support_function_primal A x)

/- Lemma 2.7 (2): replacing a set by its convex hull does not change its primal-space support
function `σ[A]`. -/
#check (SupportFunction.support_function_eq_support_function_convexHull :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E),
    SupportFunction.support_function_primal A =
      SupportFunction.support_function_primal (convexHull ℝ A))

/- Pointwise rewriting companion for `support_function_eq_support_function_convexHull`. -/
#check (SupportFunction.support_function_convexHull_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E) (x : E),
    SupportFunction.support_function_primal (convexHull ℝ A) x =
      SupportFunction.support_function_primal A x)
