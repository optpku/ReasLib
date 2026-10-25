module

public import ReasLib.Analysis.Convex.Conjugate.Exp

/- Theorem 4.5: the real scalar inner product is ordinary multiplication. -/
#check (Real.inner_apply : ∀ a b : ℝ, inner ℝ a b = a * b)

/- Theorem 4.5: the exponential conjugate is the supremum of its scalar objective. -/
#check (expConjugateObjective_eq_sSup : ∀ y : ℝ,
    conjugate_function_primal (fun x : ℝ ↦ (Real.exp x : EReal)) y =
      sSup (Set.range fun x : ℝ ↦ ((x * y - Real.exp x : ℝ) : EReal)))

/- Theorem 4.5: on the positive ray the scalar objective is bounded by `y log y - y`. -/
#check (expObjective_le_of_pos : ∀ {x y : ℝ}, 0 < y →
    ((x * y - Real.exp x : ℝ) : EReal) ≤ ((y * Real.log y - y : ℝ) : EReal))

/- Theorem 4.5: the positive conjugate value is attained at `log y`. -/
#check (expConjugateObjective_eq_of_pos : ∀ {y : ℝ}, 0 < y →
    conjugate_function_primal (fun x : ℝ ↦ (Real.exp x : EReal)) y =
      ((y * Real.log y - y : ℝ) : EReal))

/- Theorem 4.5: the conjugate is zero at zero. -/
#check (expConjugateObjective_eq_zero :
    conjugate_function_primal (fun x : ℝ ↦ (Real.exp x : EReal)) 0 = (0 : EReal))

/- Theorem 4.5: the scalar objective is unbounded above for negative dual arguments. -/
#check (exp_conjugate_function_eq_of_neg : ∀ {y : ℝ}, y < 0 →
    conjugate_function_primal (fun x : ℝ ↦ (Real.exp x : EReal)) y = ⊤)

/- Theorem 4.5: the primal Fenchel conjugate of `x ↦ exp x` is `y log y - y` for `y ≥ 0`,
and `⊤` for `y < 0`. The convention `0 log 0 = 0` is encoded by `Real.log 0 = 0`. -/
#check (exp_conjugate_function_eq : ∀ y : ℝ,
    conjugate_function_primal (fun x : ℝ ↦ (Real.exp x : EReal)) y =
      if 0 ≤ y then ((y * Real.log y - y : ℝ) : EReal) else ⊤)

/- Theorem 4.5: on the nonnegative ray the conjugate equals `y log y - y`. -/
#check (exp_conjugate_function_eq_of_nonneg : ∀ {y : ℝ}, 0 ≤ y →
    conjugate_function_primal (fun x : ℝ ↦ (Real.exp x : EReal)) y =
      ((y * Real.log y - y : ℝ) : EReal))

/- Theorem 4.5: on the negative ray the conjugate is `⊤`. -/
#check (exp_conjugate_function_eq_of_neg : ∀ {y : ℝ}, y < 0 →
    conjugate_function_primal (fun x : ℝ ↦ (Real.exp x : EReal)) y = ⊤)
