module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
public import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
public import ReasLib.Analysis.Convex.Conjugate.StrongDual

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- conjugate_function_strongDual: the Fenchel conjugate on the continuous dual is the restriction
of the algebraic-dual conjugate along the canonical map from continuous linear functionals. -/
#check (_root_.conjugate_function_strongDual : (E → EReal) → StrongDual ℝ E → EReal)

/- conjugate_function_strongDual_apply: evaluating the continuous-dual Fenchel conjugate agrees
with evaluating the algebraic-dual conjugate at the underlying linear functional. -/
#check (_root_.conjugate_function_strongDual_apply : ∀ (f : E → EReal) (y : StrongDual ℝ E),
    conjugate_function_strongDual f y = conjugate_function f y)

variable {f : E → EReal} {y : StrongDual ℝ E}

/- mem_effective_domain_conjugate_function_strongDual: membership in the effective domain of
the continuous-dual Fenchel conjugate means its value is strictly below positive infinity. -/
#check (_root_.mem_effective_domain (f := _root_.conjugate_function_strongDual f) (x := y) :
    y ∈ effective_domain (conjugate_function_strongDual f) ↔
      conjugate_function_strongDual f y < ⊤)

/- conjugateFunctionStrongDual_closedConvex: the continuous-dual Fenchel conjugate is lower
semicontinuous and convex. -/
#check (_root_.conjugateFunctionStrongDual_closedConvex : ∀ (f : E → EReal),
    LowerSemicontinuous (conjugate_function_strongDual f) ∧
      is_convex_function (conjugate_function_strongDual f))

end
