module

public import ReasLib.Analysis.Convex.Conjugate
public import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1

universe u

/- Definition 4.2: the biconjugate of an extended-real-valued function is its twice-applied
algebraic-dual conjugate restricted along the canonical double-dual evaluation. -/
#check (biconjugate_function : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E],
    (E → EReal) → E → EReal)

/- Definition 4.2: evaluating the biconjugate at `x` gives the supremum of `y x` minus the
conjugate at `y` over all algebraic dual vectors `y`. -/
#check (biconjugate_function_apply : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x : E),
    biconjugate_function f x =
      sSup (Set.range fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y))
