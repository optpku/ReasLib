module

public import Mathlib.Analysis.Convex.Function
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import ReasLib.Analysis.Convex.Function

@[expose] public section

universe u

section

variable {E : Type u}

/- Helper for Definition 2.7: under domainwise exclusion of `⊥`, the real epigraph
`{(x, r) | f x ≤ r}` agrees with the epigraph of the finite-valued restriction
`x ↦ (f x).toReal` on `effective_domain f`. -/
#check (realEpigraph_eq_toRealEpigraphOnEffectiveDomain :
  ∀ {f : E → EReal}, (∀ x ∈ effective_domain f, f x ≠ ⊥) →
    {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ effective_domain f ∧ (f p.1).toReal ≤ p.2})

variable [AddCommMonoid E] [Module ℝ E]

/- The convexity predicate is the canonical real-epigraph predicate from Definition 2.6. -/
#check (is_convex_function : (E → EReal) → Prop)

/- Definition 2.7: for a proper extended-real-valued function, convexity is equivalent to the
two-point Jensen inequality along every segment between points of `effective_domain f` with weight
in `[0, 1]`. -/
#check (is_convex_function_iff_segment_ineq :
  ∀ {f : E → EReal} [IsProperExtendedRealFunction f],
    is_convex_function f ↔
      ∀ x ∈ effective_domain f, ∀ y ∈ effective_domain f, ∀ {t : ℝ},
        t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y)

#check (is_convex_function.segment_ineq :
  ∀ {f : E → EReal} [IsProperExtendedRealFunction f], is_convex_function f →
    ∀ {x y : E}, x ∈ effective_domain f → y ∈ effective_domain f →
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y)

#check (is_convex_function_iff_convexOn_toReal :
  ∀ {f : E → EReal}, (∀ x ∈ effective_domain f, f x ≠ ⊥) →
    (is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal)))

#check (is_convex_function_iff_convexOn_toReal_of_proper :
  ∀ (f : E → EReal) [IsProperExtendedRealFunction f],
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal))

#check (convexOn_toReal_of_is_convex_function :
  ∀ {f : E → EReal}, is_convex_function f →
    (∀ x ∈ effective_domain f, f x ≠ ⊥) →
      ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal))

#check (convexOn_toReal_of_is_convex_function_of_proper :
  ∀ (f : E → EReal) [IsProperExtendedRealFunction f], is_convex_function f →
    ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal))

#check (effective_domain_convex_of_is_convex_function :
  ∀ {f : E → EReal}, is_convex_function f → Convex ℝ (effective_domain f))

#check (combo_mem_effective_domain_of_is_convex_function :
  ∀ {f : E → EReal}, is_convex_function f →
    ∀ {x y : E}, x ∈ effective_domain f → y ∈ effective_domain f →
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        t • x + (1 - t) • y ∈ effective_domain f)

end
