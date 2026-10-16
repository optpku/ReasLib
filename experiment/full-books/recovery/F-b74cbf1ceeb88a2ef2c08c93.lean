import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_22
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b74cbf1ceeb88a2ef2c08c93

open _root_.Set


-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 13.22 is `source-facing`: the source definition is a positive-modulus, nonempty
strongly convex set. Domain sampling against Chapter 5's function-side owner `StrongConvexOn`,
Chapter 2's set-side owner `IsCone`, and mathlib's `StrongConvexOn` shows that the primitive set
data is only the closed-ball inclusion property itself. The canonical owner in this chapter is
therefore `Set.StrongConvex`, while positivity and nonemptiness remain in the source-facing
wrapper `Set.StronglyConvexWith`. -/

namespace Set

/- Definition 13.22 (1), core/canonical owner: the primitive geometric data is the closed-ball
inclusion along each chord of the set. -/
/-  A set is `σ`-strongly convex when every point of each chord carries the closed ball of radius
`(σ / 2) t (1 - t) ‖x - y‖²` inside the set. -/

def recovered_0 (C : Set E) (σ : ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    Metric.closedBall (t • x + (1 - t) • y)
      ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) ⊆ C

/-  Helper for Definition 13.22: the strong-convexity radius is nonnegative when the modulus is
nonnegative and the interpolation weight lies in `[0, 1]`. -/

example : @Set.recovered_0 = @_root_.Set.StrongConvex := rfl
#print axioms Set.recovered_0

lemma recovered_1 {σ t : ℝ} {x y : E} (hσ : 0 ≤ σ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.Set.strong_convex_radius_nonneg
  | exact _root_.Set.strong_convex_radius_nonneg (σ := σ) (t := t) (x := x) (y := y) (hσ := hσ) (ht := ht)
  | solve | apply _root_.Set.strong_convex_radius_nonneg <;> assumption

#print axioms Set.recovered_1

lemma recovered_2 {σ τ t : ℝ} {x y : E} (hστ : σ ≤ τ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) ≤
      ((τ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.Set.strong_convex_radius_mono
  | exact _root_.Set.strong_convex_radius_mono (σ := σ) (τ := τ) (t := t) (x := x) (y := y) (hστ := hστ) (ht := ht)
  | solve | apply _root_.Set.strong_convex_radius_mono <;> assumption

#print axioms Set.recovered_2

theorem StrongConvex.recovered_3 {C : Set E} {σ τ : ℝ} (hστ : σ ≤ τ) (hC : StrongConvex C τ) :
    StrongConvex C σ := by
  first
  | exact _root_.Set.StrongConvex.mono
  | exact _root_.Set.StrongConvex.mono (C := C) (σ := σ) (τ := τ) (hστ := hστ) (hC := hC)
  | solve | apply _root_.Set.StrongConvex.mono <;> assumption

#print axioms Set.StrongConvex.recovered_3

abbrev StronglyConvexWith := @_root_.Set.StronglyConvexWith

instance recovered_5 {C : Set E} {σ : ℝ}
    [hC : StronglyConvexWith C σ] : Fact (StrongConvex C σ) where
  out := hC.strongConvex

/-  Expanding `StronglyConvexWith C σ` gives the defining closed-ball inclusion of
`Set.StrongConvex C σ`. -/

example : @Set.recovered_5 = @_root_.Set.instFactStrongConvexOfStronglyConvexWith := rfl
#print axioms Set.recovered_5

theorem StronglyConvexWith.recovered_6 {C : Set E} {σ : ℝ}
    (hC : StronglyConvexWith C σ) {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Metric.closedBall (t • x + (1 - t) • y)
      ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) ⊆ C := by
  first
  | exact _root_.Set.StronglyConvexWith.segment_closedBall_subset
  | exact _root_.Set.StronglyConvexWith.segment_closedBall_subset (C := C) (σ := σ) (hC := hC) (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply _root_.Set.StronglyConvexWith.segment_closedBall_subset <;> assumption

#print axioms Set.StronglyConvexWith.recovered_6

theorem StrongConvex.recovered_7 {C : Set E} {σ : ℝ} (hC : StrongConvex C σ) (hσ : 0 ≤ σ) :
    Convex ℝ C := by
  first
  | exact _root_.Set.StrongConvex.convex
  | exact _root_.Set.StrongConvex.convex (C := C) (σ := σ) (hC := hC) (hσ := hσ)
  | solve | apply _root_.Set.StrongConvex.convex <;> assumption

#print axioms Set.StrongConvex.recovered_7

theorem StronglyConvexWith.recovered_8 {C : Set E} {σ : ℝ} (hC : StronglyConvexWith C σ) :
    Convex ℝ C := by
  first
  | exact _root_.Set.StronglyConvexWith.convex
  | exact _root_.Set.StronglyConvexWith.convex (C := C) (σ := σ) (hC := hC)
  | solve | apply _root_.Set.StronglyConvexWith.convex <;> assumption

#print axioms Set.StronglyConvexWith.recovered_8

theorem recovered_9 {σ : ℝ} : StrongConvex (univ : Set E) σ := by
  first
  | exact _root_.Set.strongConvex_univ
  | exact _root_.Set.strongConvex_univ (σ := σ)
  | solve | apply _root_.Set.strongConvex_univ <;> assumption

#print axioms Set.recovered_9

instance {σ : ℝ} [Fact (0 < σ)] : StronglyConvexWith (univ : Set E) σ where
  sigma_pos := Fact.out
  nonempty := univ_nonempty
  strongConvex := strongConvex_univ

/-  Definition 13.22 (2): a set is strongly convex if it is `σ`-strongly convex for some positive
modulus `σ`. -/

abbrev recovered_11 (C : Set E) : Prop :=
  ∃ σ : ℝ, StronglyConvexWith C σ


example : @Set.recovered_11 = @_root_.Set.StronglyConvex := rfl
#print axioms Set.recovered_11
end Set

end



end Recovery_F_b74cbf1ceeb88a2ef2c08c93
