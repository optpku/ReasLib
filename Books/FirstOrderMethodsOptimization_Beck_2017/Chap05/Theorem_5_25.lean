import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Semicontinuity.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import ReasLib.Analysis.Convex.StrongConvexity

-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Semantic recall: this file is `source-facing`. The Chapter 5 owner
-- `is_strongly_convex_function f σ` packages the textbook strong-convexity assumptions, while
-- `IsMinOn` is the canonical minimizer predicate. Theorem 5.25 records the existence, uniqueness,
-- and quadratic-growth consequences of that source-facing owner.

-- Proof sketch: choose `x₀ ∈ effective_domain f` from `hdom`. The Chapter 5 owner hypothesis `hf`
-- exposes the canonical bridge `StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)`,
-- so uniqueness comes from strict convexity of the real-valued restriction. Existence follows from
-- the coercive quadratic lower bound implied by strong convexity, together with lower
-- semicontinuity and finite-dimensional compactness of a suitable sublevel set.
omit [FiniteDimensional ℝ E] in
/-- Helper for Theorem 5.25: a strongly convex extended-real-valued function is convex in the
Chapter 2 source-facing sense. -/
lemma isConvexFunction_of_isStronglyConvex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    is_convex_function f := by
  -- Transport the Chapter 5 strong-convex owner to convexity of the real-valued restriction.
  refine (is_convex_function_iff_convexOn_toReal (f := f) (fun x _ ↦ hf.ne_bot x)).2 ?_
  have hstrict :
      StrictConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) :=
    (strongConvexOn_toReal_of_is_strongly_convex_function hf).strictConvexOn hf.sigma_pos
  -- Strict convexity is stronger than the convexity bridge required by Chapter 2.
  exact hstrict.convexOn

omit [FiniteDimensional ℝ E] in
/- Helper for Theorem 5.25: one subgradient witness for a strongly convex function bounds every
real sublevel set, which is the coercivity input needed for the global-minimizer theorem. -/
#check (strongConvexSubgradientLowerBound :
  ∀ {f : E → EReal} {σ : ℝ}, 0 < σ → (∀ z, f z ≠ ⊥) →
    StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal) →
      ∀ x : E, ∀ (g : Module.Dual ℝ E), g ∈ ∂ f(x) → ∀ y ∈ effective_domain f,
        f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal))
/- Helper for Theorem 5.25: one subgradient witness for a strongly convex function bounds every
real sublevel set, which is the coercivity input needed for the global-minimizer theorem. -/
#check (boundedRealSublevelSets_of_stronglyConvexSubgradient :
  ∀ {f : E → EReal} {σ : ℝ}, is_strongly_convex_function f σ →
    (x0 : E) → x0 ∈ effective_domain f →
      {g : Module.Dual ℝ E} → g ∈ ∂f(x0) →
        ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)})
/-- Theorem 5.25 (1): a closed `σ`-strongly convex extended-real-valued function with nonempty
effective domain has a unique global minimizer. The no-`-∞` and positivity clauses are carried by
the source-facing owner `is_strongly_convex_function f σ`, while domain nonemptiness remains an
explicit hypothesis because it is not part of that owner. -/
theorem existsUnique_isMinOn_univ_of_closed_strongly_convex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hdom : (effective_domain f).Nonempty) (hclosed : LowerSemicontinuous f) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  have hproper : IsProperExtendedRealFunction f := ⟨hf.ne_bot, hdom⟩
  have hconv : is_convex_function f := isConvexFunction_of_isStronglyConvex hf
  -- First choose one effective-domain point with a subgradient.
  obtain ⟨x0, hx0, hg_nonempty⟩ :=
    exists_subdifferentiable_point_in_effective_domain_of_convex_of_effective_domain_nonempty
      f hconv hdom
  obtain ⟨g, hg⟩ := hg_nonempty
  have hlevel :
      ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)} :=
    boundedRealSublevelSets_of_stronglyConvexSubgradient hf x0 hx0 hg
  -- The bounded real sublevel sets and lower semicontinuity give one global minimizer.
  obtain ⟨xStar, hxStar, hxStarMin⟩ :=
    exists_isMinOn_univ_of_bounded_real_sublevelSets f hproper hclosed hlevel
  refine ⟨xStar, hxStarMin, ?_⟩
  intro y hy
  have hstrict :
      StrictConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    (strongConvexOn_toReal_of_is_strongly_convex_function hf).strictConvexOn hf.sigma_pos
  have hy_zero : (0 : Module.Dual ℝ E) ∈ ∂ f(y) :=
    (isMinOn_univ_iff_zero_mem_subdifferential (f := f) hdom).mp hy
  have hy_dom : y ∈ effective_domain f := (mem_subdifferential.mp hy_zero).1
  have hxStarMinReal :
      IsMinOn (fun z ↦ (f z).toReal) (effective_domain f) xStar := by
    rw [isMinOn_iff]
    intro z hz
    have hxStar_coe : (((f xStar).toReal : ℝ) : EReal) = f xStar := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxStar)) (hf.ne_bot xStar)
    have hz_coe : (((f z).toReal : ℝ) : EReal) = f z := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hf.ne_bot z)
    have hmin : f xStar ≤ f z := (isMinOn_iff.mp hxStarMin) z (by simp)
    rw [← hxStar_coe, ← hz_coe] at hmin
    exact_mod_cast hmin
  have hyMinReal :
      IsMinOn (fun z ↦ (f z).toReal) (effective_domain f) y := by
    rw [isMinOn_iff]
    intro z hz
    have hy_coe : (((f y).toReal : ℝ) : EReal) = f y := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hy_dom)) (hf.ne_bot y)
    have hz_coe : (((f z).toReal : ℝ) : EReal) = f z := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hf.ne_bot z)
    have hmin : f y ≤ f z := (isMinOn_iff.mp hy) z (by simp)
    rw [← hy_coe, ← hz_coe] at hmin
    exact_mod_cast hmin
  -- Strict convexity identifies any two global minimizers once both lie in the effective domain.
  exact (StrictConvexOn.eq_of_isMinOn (x := xStar) (y := y) hstrict
    hxStarMinReal hyMinReal hxStar hy_dom).symm

-- Proof sketch: unfold the segment inequality from `hf` at `xStar` and `x`, then use the global
-- minimizing property of `xStar` on `Set.univ` to bound the intermediate point values from below by
-- `f xStar`. Rearranging the resulting Jensen estimate yields the quadratic growth inequality.
omit [FiniteDimensional ℝ E] in
/-- Theorem 5.25 (2): if `xStar` is a global minimizer of a `σ`-strongly convex extended-real-
valued function, then every `x ∈ effective_domain f` satisfies the quadratic growth bound above
the minimum. This is the extended-real rendering of the textbook estimate
`f(x) - f(x^*) ≥ (σ / 2) ‖x - x^*‖²`. -/
theorem lower_quadratic_bound_of_isMinOn_of_strongly_convex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar) (x : E) (hx : x ∈ effective_domain f) :
    f x ≥ f xStar + ((((σ / 2) * ‖x - xStar‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  have hzero : (0 : Module.Dual ℝ E) ∈ ∂ f(xStar) :=
    (isMinOn_univ_iff_zero_mem_subdifferential (f := f) ⟨x, hx⟩).mp hxStar
  have hquad :=
    strongConvexSubgradientLowerBound hf.sigma_pos hf.ne_bot
      (strongConvexOn_toReal_of_is_strongly_convex_function hf)
  -- Specialize the quadratic support inequality at the minimizer, where the subgradient is zero.
  simpa using hquad xStar (0 : Module.Dual ℝ E) hzero x hx

end
