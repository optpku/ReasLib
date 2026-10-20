module

public import ReasLib.Analysis.Convex.Segment

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 1.12: the closed line segment between two points in a real vector space is the
canonical mathlib set `segment ℝ x y`; the companion declarations below record the textbook
one-parameter formulas for the closed and open line segments. -/
#check (segment ℝ : E → E → Set E)

/- Definition 1.12: companion characterization of membership in the closed line segment `segment ℝ x y` by the textbook one-parameter formula. -/
#check (mem_segment_iff_exists_real : ∀ {x y z : E}, z ∈ segment ℝ x y ↔ ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z)

/- Definition 1.12: the textbook open line segment in a real vector space is obtained from the canonical
mathlib `openSegment ℝ x y` by removing the left endpoint, which changes only the diagonal case
`x = y`. -/
#check (openLineSegment : E → E → Set E)

/- Definition 1.12: when the endpoints are distinct, the textbook open line segment agrees with mathlib's
`openSegment`. -/
#check (openLineSegment_eq_openSegment : ∀ {x y : E}, x ≠ y →
  openLineSegment x y = openSegment ℝ x y)

/- Definition 1.12: when the endpoints are distinct, membership in the textbook open line segment is given by the
one-parameter formula with parameter in `(0,1)`. -/
#check (mem_openLineSegment_iff : ∀ {x y z : E}, x ≠ y →
  (z ∈ openLineSegment x y ↔
    ∃ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z))

/- Definition 1.12: the textbook open line segment from a point to itself is empty. -/
#check (openLineSegment_self : ∀ x : E, openLineSegment x x = (∅ : Set E))

end
