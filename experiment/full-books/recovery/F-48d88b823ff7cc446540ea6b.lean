import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_18
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_48d88b823ff7cc446540ea6b




-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u

section AffineData

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {l : ℕ}

/- Assumption 13.18 is `source-facing`: it singles out an initial point for the finite-hull
quadratic problem on a finite family of vertices `a_i`.

Domain sampling against the surrounding project and mathlib identifies the canonical owners:
- a plain objective function `f_q : E → ℝ` for the quadratic objective;
- `convexHull ℝ (Set.range a)` for the feasible polytope `Ω = conv{a₁, …, a_l}`;
- `stdSimplex ℝ (Fin l)` for the simplex weights `v⁰`;
- `positiveOrthant l` from Chapter 1 for the strict-positivity condition on those weights.

The clean public interface is therefore a `Prop`-valued class on `(f_q, a, x0, v0)`, rather than a
matrix-based wrapper for the notation `A v⁰`. -/

/-  Assumption 13.18: the starting point `x0 = x⁰` has quadratic objective value strictly below
every vertex value `f_q(a_i)`, where `Ω = conv{a₁, …, a_l}`, and `x0` is the barycentric
combination of the vertices `a_i` with strictly positive simplex weights `v0 = v⁰`. -/


theorem IsStrictVertexSublevelInitialPoint.recovered_1
    {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)}
    (h : IsStrictVertexSublevelInitialPoint f_q a x0 v0) (i : Fin l) :
    0 < v0 i := by
  first
  | exact _root_.IsStrictVertexSublevelInitialPoint.weight_pos
  | exact _root_.IsStrictVertexSublevelInitialPoint.weight_pos (f_q := f_q) (a := a) (x0 := x0) (v0 := v0) (h := h) (i := i)
  | solve | apply _root_.IsStrictVertexSublevelInitialPoint.weight_pos <;> assumption

#print axioms IsStrictVertexSublevelInitialPoint.recovered_1
section FeasibleSet

variable {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)}

local notation "Ω" => convexHull ℝ (Set.range a)

/-  Helper for Assumption 13.18: a finite barycentric sum with nonnegative weights summing to `1`
belongs to the convex hull of the corresponding vertex family. -/

lemma recovered_2
    (w : Fin l → ℝ) {x : E}
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hx : x = ∑ i, w i • a i) :
    x ∈ convexHull ℝ (Set.range a) := by
  first
  | exact _root_.weighted_sum_mem_convexHull_range
  | exact _root_.weighted_sum_mem_convexHull_range (w := w) (x := x) (hw_nonneg := hw_nonneg) (hw_sum := hw_sum) (hx := hx)
  | solve | apply _root_.weighted_sum_mem_convexHull_range <;> assumption

#print axioms recovered_2

theorem IsStrictVertexSublevelInitialPoint.recovered_3
    (h : IsStrictVertexSublevelInitialPoint f_q a x0 v0) :
    x0 ∈ Ω := by
  first
  | exact _root_.IsStrictVertexSublevelInitialPoint.mem_feasible_set
  | exact _root_.IsStrictVertexSublevelInitialPoint.mem_feasible_set (h := h)
  | solve | apply _root_.IsStrictVertexSublevelInitialPoint.mem_feasible_set <;> assumption

#print axioms IsStrictVertexSublevelInitialPoint.recovered_3
end FeasibleSet

end AffineData

section InteriorFeasibleSet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l : ℕ}
variable {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)}

local notation "Ω" => convexHull ℝ (Set.range a)

-- Proof sketch: view `Ω` through the standard finite-dimensional normed real convex-hull
-- interface; the nonempty-interior hypothesis is the full-dimensional bridge, and strictly
-- positive barycentric coordinates then place `x0` in the interior via the usual affine-basis
-- interior description of a finite convex hull.
/-  In the standard finite-dimensional normed real setting, a strictly positive barycentric
starting point lies in `interior Ω` whenever `Ω` has nonempty interior. -/

theorem IsStrictVertexSublevelInitialPoint.recovered_4
    (h : IsStrictVertexSublevelInitialPoint f_q a x0 v0)
    (hΩ : (interior Ω).Nonempty) :
    x0 ∈ interior Ω := by
  first
  | exact _root_.IsStrictVertexSublevelInitialPoint.mem_interior_feasible_set
  | exact _root_.IsStrictVertexSublevelInitialPoint.mem_interior_feasible_set (h := h) (hΩ := hΩ)
  | solve | apply _root_.IsStrictVertexSublevelInitialPoint.mem_interior_feasible_set <;> assumption

#print axioms IsStrictVertexSublevelInitialPoint.recovered_4
end InteriorFeasibleSet



end Recovery_F_48d88b823ff7cc446540ea6b
