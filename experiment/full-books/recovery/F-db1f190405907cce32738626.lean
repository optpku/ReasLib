import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_db1f190405907cce32738626



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Proof sketch: parametrize the chord from `x` to `y` by `AffineMap.lineMap x y`, compare the
-- restriction of `f` with the quadratic barrier determined by `fderiv ℝ f x`, and use the
-- derivative-Lipschitz clause of `is_l_smooth_on` along the segment inside the convex set `D`.
/-  Companion bridge for Lemma 5.7: on a convex set, `L`-smoothness gives the Banach-space
quadratic upper model with the Fréchet derivative as linear term. -/

theorem recovered_0 {L : NNReal} {D : Set E} {f : E → ℝ}
    (hD : Convex ℝ D) (hf : is_l_smooth_on f D L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤
      f x + fderiv ℝ f x (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.is_l_smooth_on_fderiv_descent
  | exact _root_.is_l_smooth_on_fderiv_descent (L := L) (D := D) (f := f) (hD := hD) (hf := hf) (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply _root_.is_l_smooth_on_fderiv_descent <;> assumption

#print axioms recovered_0

theorem recovered_1 {L : NNReal} {f : E → ℝ}
    (hf : is_l_smooth_on f Set.univ L) (x y : E) :
    f y ≤
      f x + fderiv ℝ f x (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.is_l_smooth_on_univ_fderiv_descent
  | exact _root_.is_l_smooth_on_univ_fderiv_descent (L := L) (f := f) (hf := hf) (x := x) (y := y)
  | solve | apply _root_.is_l_smooth_on_univ_fderiv_descent <;> assumption

#print axioms recovered_1
section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Lemma 5.7 is `source-facing`: its content is the quadratic upper model on a convex set. The
Chapter 5 owner abstraction for smoothness on a set is `is_l_smooth_on` from Definition 5.2, so
the convexity of `D` is kept as its own hypothesis instead of being rebundled into a local
wrapper. The source-facing linear term is the ambient gradient `∇ f x`; this matches the chapter
owner API, which controls ambient differentiability on `D`, without introducing the stronger
within-set uniqueness hypotheses that would be needed to justify `gradientWithin`. -/

-- Proof sketch: parametrize the segment from `x` to `y`, use convexity of `D` to keep the segment
-- inside the domain, differentiate `t ↦ f (x + t • (y - x))`, integrate the resulting derivative,
-- and bound the error term with Cauchy--Schwarz together with the `L`-Lipschitz control of the
-- ambient gradient field encoded by `is_l_smooth_on f D L`.
/-  Lemma 5.7: if `D` is convex and `f` is `L`-smooth on `D`, then
`f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖x - y‖²` for all `x, y ∈ D`. -/

theorem recovered_2 {L : NNReal} {D : Set E} {f : E → ℝ}
    (hD : Convex ℝ D) (hf : is_l_smooth_on f D L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.is_l_smooth_on_descent_lemma
  | exact _root_.is_l_smooth_on_descent_lemma (L := L) (D := D) (f := f) (hD := hD) (hf := hf) (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply _root_.is_l_smooth_on_descent_lemma <;> assumption

#print axioms recovered_2

theorem recovered_3 {L : NNReal} {f : E → ℝ}
    (hf : is_l_smooth_on f Set.univ L) (x y : E) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.is_l_smooth_on_univ_descent_lemma
  | exact _root_.is_l_smooth_on_univ_descent_lemma (L := L) (f := f) (hf := hf) (x := x) (y := y)
  | solve | apply _root_.is_l_smooth_on_univ_descent_lemma <;> assumption

#print axioms recovered_3
end


end

end


end Recovery_F_db1f190405907cce32738626
