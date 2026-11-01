import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Lemma_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Definition_3_2
import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau
import ReasLib.MergeRecovery.PrivateAccess

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Theorem 4.2 is `source-facing` in the chapter conjugacy API: it states the biconjugate
identity for a proper, closed, convex `EReal`-valued function. Chapter 2's
`IsProperExtendedRealFunction` and `is_convex_function` together with Mathlib's
`LowerSemicontinuous` and Definition 4.2's `biconjugate_function` (built on Definition 4.1's
`conjugate_function`) provide the ambient notions. The textbook proper/closed/convex statement
remains the unique labeled main entry in this item file: for general `EReal`-valued functions the
properness hypothesis is semantically active, because allowing `⊥` changes the biconjugate. -/
private lemma conjugateFunction_neBot_of_proper
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E) :
    conjugate_function f y ≠ ⊥ := by
  rcases hproper.effective_domain_nonempty with ⟨z, hz⟩
  lift f z to ℝ using ⟨hz.ne, hproper.ne_bot z⟩ with fz hfz
  -- Evaluate the conjugate at one finite primal point.
  have hz' : ((y z : EReal) - f z) ≤ conjugate_function f y := by
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self z)
  have hterm_ne_bot : ((y z : EReal) - f z) ≠ ⊥ := by
    rw [← hfz]
    simpa [EReal.coe_sub] using EReal.coe_ne_bot (y z - fz)
  exact bot_lt_iff_ne_bot.mp <| (bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hz'

-- Helper for Theorem 4.2: a subgradient at `x` bounds `conjugate_function f g` above by the
-- affine support value `(g x : EReal) - f x`.
section

variable [FiniteDimensional ℝ E]

/- Helper for Theorem 4.2: a proper convex function admits a dual vector where its conjugate is
finite. -/
end

-- Helper for Theorem 4.2: a pointwise bound on the Fenchel integrand over `effective_domain f`
-- bounds `conjugate_function f y` by the same real constant.
section

variable [FiniteDimensional ℝ E]

/- Helper for Theorem 4.2: every real level strictly below `f x` lies strictly below
`biconjugate_function f x`. -/
end

end
