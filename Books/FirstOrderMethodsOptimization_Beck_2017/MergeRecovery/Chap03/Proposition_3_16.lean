import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_16
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_14
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Data.Real.Sign
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

open InnerProductSpace (toDualMap)
open scoped Gradient

/- Proposition 3.16 is a `bridge/view` item in the chapter real-valued subdifferential API. The
owner abstraction is `subdifferentialAt`, and the source-facing scalar-slope statement is expressed
through its canonical one-dimensional vector-side bridge `innerProductSubdifferentialAt` from Theorem
3.4 rather than through an ad hoc encoding of real slopes as elements of `StrongDual ℝ ℝ`. -/
-- Semantic recall note: `lean_leansearch` found real-abs differentiability lemmas such as
-- `hasStrictDerivAt_abs` and `not_differentiableAt_abs_zero`, which support the same piecewise
-- split but do not replace this chapter-local Euclidean subdifferential statement.

lemma source0_mem_euclideanSubdifferentialAt_abs_zero_iff {z : ℝ} :
    z ∈ innerProductSubdifferentialAt (fun y : ℝ ↦ |y|) 0 ↔ z ∈ Set.Icc (-1 : ℝ) 1 := by
  -- Rewrite the Euclidean subgradient condition to the scalar supporting-line inequality.
  rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff]
  simp only [sub_zero, abs_zero, zero_add]
  have happly : ∀ y : ℝ, (toDualMap ℝ ℝ z : Module.Dual ℝ ℝ) y = z * y := by
    intro y
    simpa [InnerProductSpace.toDualMap_apply_apply] using (RCLike.inner_apply' z y)
  constructor
  · intro hz
    constructor
    · -- Testing the supporting-line inequality at `y = -1` yields the lower bound `-1 ≤ z`.
      have hneg : |(-1 : ℝ)| ≥ z * (-1 : ℝ) := by
        simpa [happly (-1)] using hz (-1)
      norm_num at hneg
      linarith
    · -- Testing the supporting-line inequality at `y = 1` yields the upper bound `z ≤ 1`.
      have hpos : |(1 : ℝ)| ≥ z * (1 : ℝ) := by
        simpa [happly 1] using hz 1
      norm_num at hpos
      linarith
  · intro hz y
    -- Every slope in `[-1, 1]` defines a valid supporting line at the origin.
    simpa [happly y] using abs_subgradientIneq_zero_of_mem_Icc hz y

/- Helper for Proposition 3.16: the one-dimensional gradient of `x ↦ |x|` is `Real.sign x`. -/
theorem source0_euclidean_subdifferentialAt_abs_eq_piecewise
    (x : ℝ) :
    innerProductSubdifferentialAt (fun y : ℝ ↦ |y|) x =
      if x = 0 then
        Set.Icc (-1 : ℝ) 1
      else
        {Real.sign x} := by
  by_cases hx : x = 0
  · subst x
    -- At the origin, both sides reduce to the same interval-membership criterion.
    ext z
    rw [if_pos rfl]
    exact source0_mem_euclideanSubdifferentialAt_abs_zero_iff
  · have hconvex : ConvexOn ℝ Set.univ (fun y : ℝ ↦ |y|) := by
      -- Reuse the standard convexity of the norm and rewrite `‖y‖` as `|y|` on `ℝ`.
      simpa [Real.norm_eq_abs] using!
        (convexOn_univ_norm : ConvexOn ℝ Set.univ (fun y : ℝ ↦ ‖y‖))
    have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ |y|) x :=
      differentiableAt_abs hx
    -- Away from the origin, Proposition 3.14 identifies the subdifferential with the singleton
    -- containing the gradient, and the gradient simplifies to `Real.sign x`.
    rw [if_neg hx]
    simpa [gradient_abs_eq_sign x] using
      (source0_euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt
        hconvex hdiff)

/- Proposition 3.16 (1): for the one-dimensional function `g(x) = |x|`, the Euclidean/vector-side
subdifferential at `0` is the interval `[-1, 1]`. The left-hand side is the canonical
one-dimensional bridge `innerProductSubdifferentialAt`, so the result is stated directly as a set of
real slopes. -/
@[simp] theorem source0_euclidean_subdifferentialAt_abs_zero :
    innerProductSubdifferentialAt (fun y : ℝ ↦ |y|) 0 = Set.Icc (-1 : ℝ) 1 := by
  simpa using source0_euclidean_subdifferentialAt_abs_eq_piecewise 0

/- Proposition 3.16 (2): for the one-dimensional function `g(x) = |x|`, the Euclidean/vector-side
subdifferential away from `0` is the singleton containing the slope `Real.sign x`. The left-hand
side is the canonical one-dimensional bridge `innerProductSubdifferentialAt`, so the result is stated
directly as a set of real slopes. -/
theorem source0_euclidean_subdifferentialAt_abs_eq_singleton_sign_of_ne_zero
    {x : ℝ} (hx : x ≠ 0) :
    innerProductSubdifferentialAt (fun y : ℝ ↦ |y|) x = {Real.sign x} := by
  simpa [hx] using source0_euclidean_subdifferentialAt_abs_eq_piecewise x

/- Callable companion for Proposition 3.16: scalar membership in the Euclidean/vector-side
subdifferential of `x ↦ |x|` is exactly the sign condition away from `0` together with the interval
constraint `[-1, 1]` at `0`. -/
theorem source0_mem_euclideanSubdifferentialAt_abs_iff_sign_or_bound
    {x z : ℝ} :
    z ∈ innerProductSubdifferentialAt (fun y : ℝ ↦ |y|) x ↔
      (x ≠ 0 → z = Real.sign x) ∧ (x = 0 → |z| ≤ 1) := by
  by_cases hx : x = 0
  · subst hx
    rw [source0_euclidean_subdifferentialAt_abs_zero, Set.mem_Icc]
    constructor
    · rintro ⟨hz_left, hz_right⟩
      constructor
      · intro h
        exact (h rfl).elim
      · intro _
        exact abs_le.2 ⟨hz_left, hz_right⟩
    · rintro ⟨_, hz⟩
      exact abs_le.1 (hz rfl)
  · rw [source0_euclidean_subdifferentialAt_abs_eq_singleton_sign_of_ne_zero hx, Set.mem_singleton_iff]
    constructor
    · intro hz
      constructor
      · intro _
        simpa using hz
      · intro hzero
        exact (hx hzero).elim
    · rintro ⟨hz, _⟩
      exact hz hx

end
