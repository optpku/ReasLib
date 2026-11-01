module

public import ReasLib.Optimization.Optimality.StrictVertexSublevel

open scoped BigOperators

universe u

section AffineData

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {l : ℕ}

/- Assumption 13.18: An initial point has objective value strictly below every vertex value
and is their weighted sum with strictly positive simplex coordinates. -/
#check (IsStrictVertexSublevelInitialPoint :
  (E → ℝ) → (Fin l → E) → E → stdSimplex ℝ (Fin l) → Prop)

/- Assumption 13.18: A strict-vertex-sublevel initial point has positive simplex coordinates. -/
#check (IsStrictVertexSublevelInitialPoint.weight_pos :
  ∀ {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)},
    IsStrictVertexSublevelInitialPoint f_q a x0 v0 → ∀ i : Fin l, 0 < v0 i)

/- Assumption 13.18: A nonnegative normalized weighted sum belongs to the vertex convex hull. -/
#check (weighted_sum_mem_convexHull_range :
  ∀ {a : Fin l → E} (w : Fin l → ℝ) {x : E},
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (x = ∑ i, w i • a i) →
      x ∈ convexHull ℝ (Set.range a))

/- Assumption 13.18: The initial point belongs to the feasible vertex convex hull. -/
#check (IsStrictVertexSublevelInitialPoint.mem_feasible_set :
  ∀ {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)},
    IsStrictVertexSublevelInitialPoint f_q a x0 v0 → x0 ∈ convexHull ℝ (Set.range a))

end AffineData

section InteriorFeasibleSet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l : ℕ}

/- Assumption 13.18: The initial point is interior to the feasible vertex convex hull
whenever that hull has nonempty interior. -/
#check (IsStrictVertexSublevelInitialPoint.mem_interior_feasible_set :
  ∀ {f_q : E → ℝ} {a : Fin l → E} {x0 : E} {v0 : stdSimplex ℝ (Fin l)},
    IsStrictVertexSublevelInitialPoint f_q a x0 v0 →
      (interior (convexHull ℝ (Set.range a))).Nonempty →
        x0 ∈ interior (convexHull ℝ (Set.range a)))

end InteriorFeasibleSet
