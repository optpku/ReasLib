import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_11
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau
import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
import ReasLib.Data.EReal.Operations

universe u

/- Theorem 4.10 -/
#check (conjugateObjective_le_pairingSub_of_memSubdifferential :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
      (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
      (hy : y ∈ ∂ f(x)) (z : E),
      ((y z : EReal) - f z) ≤ (y x : EReal) - f x)

/- Theorem 4.10 -/
#check (mem_subdifferential_of_conjugate_le_pairingSub :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
      (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
      (hx : x ∈ effective_domain f)
      (hle : conjugate_function f y ≤ (y x : EReal) - f x),
      y ∈ ∂ f(x))

/- Theorem 4.10 -/
#check (pairing_eq_add_conjugate_iff_mem_subdifferential :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
      (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) (x : E) (y : Module.Dual ℝ E),
      (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x))

/- Theorem 4.10 -/
#check (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
      (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
      (y : Module.Dual ℝ E),
      (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x))

/- Theorem 4.10 -/
#check (conjugateFunctionNeBot_ofProper :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E),
      conjugate_function f y ≠ ⊥)

/- Theorem 4.10 -/
#check (eq_add_iff_left_eq_sub_of_ne_bot :
    ∀ {a b c : EReal} (ha_ne_bot : a ≠ ⊥) (hb_ne_bot : b ≠ ⊥) (hc_ne_top : c ≠ ⊤),
      c = a + b ↔ a = c - b)

/- Theorem 4.10 -/
#check (primalSub_eq_biconjugateSub_iff_of_proper_closedConvex :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
      (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
      (x : E) (y : Module.Dual ℝ E),
      f x = (y x : EReal) - conjugate_function f y ↔
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          (y x : EReal) - conjugate_function f y)

/- Theorem 4.10 -/
#check (biconjugateValue_ne_bot_of_proper_convex :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
      (hf_convex : is_convex_function f) (x : E),
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ≠ ⊥)

/- Theorem 4.10 -/
#check (primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
      (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
      (x : E) (y : Module.Dual ℝ E),
      (y x : EReal) = f x + conjugate_function f y ↔
        (y x : EReal) = conjugate_function f y +
          conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x))

/- Theorem 4.10 -/
#check (conjugatePairingEq_iff_eval_mem_subdifferential :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
      (y : Module.Dual ℝ E),
      (y x : EReal) = conjugate_function f y +
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ↔
        Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y))

/- Theorem 4.10 -/
#check (pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
      (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
      (x : E) (y : Module.Dual ℝ E),
      (y x : EReal) = f x + conjugate_function f y ↔
        Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y))
