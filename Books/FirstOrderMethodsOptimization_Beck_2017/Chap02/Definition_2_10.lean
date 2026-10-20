import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import ReasLib.Analysis.Convex.SupportFunction

universe u

/- Definition 2.10: if `C` is represented by a nonempty finite set `s`, then the support
function of `C` at `y` is the maximum of the finitely many values `y b` for `b ∈ s`. -/
#check (SupportFunction.support_function_finset_eq_sup' :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (s : Finset E) (hs : s.Nonempty) (y : Module.Dual ℝ E),
    SupportFunction.support_function (s : Set E) y = s.sup' hs (fun b ↦ (y b : EReal)))
