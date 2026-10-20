module

public import ReasLib.Analysis.Convex.Continuous

open scoped Topology

/- Helper for Theorem 2.10: a point of a convex subset of `ℝ` that is not interior must be an
order endpoint of that set. -/
#check (_root_.endpointOrder_of_mem_convex_not_mem_interior :
    ∀ {s : Set ℝ} (hs : Convex ℝ s) {x : ℝ} (_hx : x ∈ s) (hx_int : x ∉ interior s),
    (∀ y ∈ s, x ≤ y) ∨ (∀ y ∈ s, y ≤ x))

/- Helper for Theorem 2.10: lower semicontinuity of `f` transfers to lower semicontinuity of the
finite-valued restriction `x ↦ (f x).toReal` on `effective_domain f`. -/
#check (_root_.lowerSemicontinuousWithinAt_toReal_effectiveDomain :
    ∀ {f : ℝ → EReal} (h_closed : LowerSemicontinuous f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ}
    (ha : a ∈ effective_domain f),
    LowerSemicontinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a)

section

variable {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hleft : ∀ y ∈ effective_domain f, a ≤ y)

/- Helper for Theorem 2.10: at a left endpoint of the effective domain, convexity gives an affine
upper bound that forces right continuity of `x ↦ (f x).toReal`. -/
#check (_root_.continuousOn_toReal_effective_domain h_closed h_convex h_ne_bot a ha :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a)

end

section

variable {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hright : ∀ y ∈ effective_domain f, y ≤ a)

/- Helper for Theorem 2.10: the right-endpoint case is the symmetric affine-chord estimate for
`x ↦ (f x).toReal`. -/
#check (_root_.continuousOn_toReal_effective_domain h_closed h_convex h_ne_bot a ha :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a)

end

/- Helper for Theorem 2.10: the finite-valued restriction `x ↦ (f x).toReal` is continuous on
`effective_domain f` once lower semicontinuity handles the lower bound and convexity handles the
endpoint upper bound. -/
#check (_root_.continuousOn_toReal_effective_domain :
    ∀ {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥),
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f))

/- Theorem 2.10: a proper closed convex extended-real-valued function on `ℝ` is continuous on its
effective domain. Here properness is expressed by `IsProperExtendedRealFunction`, closedness by
`LowerSemicontinuous`, and convexity by the chapter owner predicate `is_convex_function`. -/
#check (_root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate :
    ∀ {f : ℝ → EReal} (hproper : IsProperExtendedRealFunction f) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f),
    ContinuousOn f (effective_domain f))

/- Companion bridge: if `f` never takes the value `⊥` on `effective_domain f`, then the
finite-valued restriction `x ↦ (f x).toReal` is continuous on `effective_domain f`. -/
#check (_root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate :
    ∀ {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥),
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f))

/- Proper specialization of the `toReal` bridge in Theorem 2.10: properness supplies the exact
`⊥`-exclusion hypothesis needed for `EReal.toReal`. -/
#check (_root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper :
    ∀ {f : ℝ → EReal} [IsProperExtendedRealFunction f] (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f),
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f))

