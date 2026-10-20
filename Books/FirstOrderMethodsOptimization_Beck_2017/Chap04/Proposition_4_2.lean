import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate

universe u

/- Proposition 4.2: Fenchel's inequality. For a proper extended-real-valued function `f`, the sum
of `f x` and its conjugate at `y` dominates the dual pairing `⟨y, x⟩`, written here as `y x`. -/
#check (fenchel_inequality : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x : E) (y : Module.Dual ℝ E) (hproper : IsProperExtendedRealFunction f),
    f x + conjugate_function f y ≥ (y x : EReal))
