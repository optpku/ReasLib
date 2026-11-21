module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Analysis.Convex.ConstrainedFunction
public import ReasLib.Data.EReal.Function
public import ReasLib.Order.Minimizer
public import ReasLib.Analysis.Matrix.PosDef

@[expose] public section

open Matrix

noncomputable section

section

variable {n l : ℕ}

/-- The convex hull of a finite family of points in a real coordinate space. -/
def polytope_quadratic_feasible_set (a : Fin l → (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range a)

/-- The quadratic objective `x ↦ (1 / 2) xᵀ Q x + bᵀ x` associated to a real matrix and linear term. -/
abbrev polytope_quadratic_objective
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  quadratic_affine_function Q b 0

/-- Evaluating the quadratic objective gives `(1 / 2) xᵀ Q x + bᵀ x`. -/
@[simp] theorem polytope_quadratic_objective_apply
    (Q : Matrix (Fin n) (Fin n) ℝ) (b x : (Fin n → ℝ)) :
    polytope_quadratic_objective Q b x =
      (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) + dotProduct b x := by
  simp [polytope_quadratic_objective]

/-- The extended-real quadratic objective restricted to the convex hull of a finite family,
with value `⊤` outside that hull. -/
abbrev polytope_quadratic_problem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) : (Fin n → ℝ) → EReal :=
  constrained_problem_objective
    (polytope_quadratic_objective Q b).toEReal
    (polytope_quadratic_feasible_set a)

/-- On the finite convex hull, the constrained quadratic objective equals the real quadratic
objective coerced to the extended reals. -/
@[simp] theorem polytope_quadratic_problem_of_mem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) {x : (Fin n → ℝ)}
    (hx : x ∈ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = polytope_quadratic_objective Q b x := by
  simpa [polytope_quadratic_problem] using
    constrained_problem_objective_of_mem (polytope_quadratic_objective Q b).toEReal hx

/-- Outside the finite convex hull, the constrained quadratic objective takes the value `⊤`. -/
@[simp] theorem polytope_quadratic_problem_of_not_mem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) {x : (Fin n → ℝ)}
    (hx : x ∉ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = ⊤ := by
  simpa [polytope_quadratic_problem] using
    constrained_problem_objective_of_not_mem (polytope_quadratic_objective Q b).toEReal hx

/-- The extended-real optimal value of a quadratic objective on a finite convex hull, defined
as the infimum of the range of its constrained objective. -/
def polytope_quadratic_optimal_value
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) : EReal :=
  sInf (Set.range (polytope_quadratic_problem Q b a))

/-- The optimal value equals the extended-real infimum of the range of the constrained
quadratic objective. -/
theorem polytope_quadratic_optimal_value_eq_sInf
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) :
    polytope_quadratic_optimal_value Q b a =
      sInf (Set.range (polytope_quadratic_problem Q b a)) :=
  rfl


/-- Every vertex `a_i` belongs to the feasible polytope `Ω = conv{a₁, …, a_l}`. -/
theorem polytope_quadratic_vertex_mem_feasible_set
    (a : Fin l → (Fin n → ℝ)) (i : Fin l) :
    a i ∈ polytope_quadratic_feasible_set a := by
  exact subset_convexHull ℝ (Set.range a) ⟨i, rfl⟩


-- Proof sketch: a linear functional attains the same minimum on a convex hull as on the
-- generating vertices. Therefore a minimizing vertex index produces a canonical `IsMinOn`
-- witness for the linearized subproblem over `Ω`.
/-- A minimizing vertex index in the quadratic model yields a canonical minimizer of the linearized
objective over the full feasible polytope `Ω = conv{a₁, …, a_l}`. -/
theorem polytope_quadratic_linearized_isMinOn_feasible_set_of_mem_vertex_argmin
    {Q : Matrix (Fin n) (Fin n) ℝ} {b : (Fin n → ℝ)} {a : Fin l → (Fin n → ℝ)} {xk : (Fin n → ℝ)} {i : Fin l}
    (hi :
      i ∈ unconstrained_problem_solutions
        (fun i : Fin l ↦ dotProduct (a i) (Q *ᵥ xk + b))) :
    IsMinOn (fun y ↦ dotProduct y (Q *ᵥ xk + b)) (polytope_quadratic_feasible_set a) (a i) :=
  by
    -- Rewrite the discrete argmin certificate into pointwise bounds on every vertex.
    rw [isMinOn_iff]
    intro y hy
    let g : (Fin n → ℝ) := Q *ᵥ xk + b
    have hi' := mem_unconstrained_problem_solutions_iff_forall_le.mp hi
    have hverts : ∀ j : Fin l, dotProduct (a i) g ≤ dotProduct (a j) g := by
      intro j
      simpa [g] using hi' j
    have hlin : IsLinearMap ℝ (fun z : (Fin n → ℝ) ↦ dotProduct z g) := by
      refine ⟨?_, ?_⟩
      · intro u v
        simp
      · intro c u
        simp
    -- The supporting halfspace is convex and contains every generating vertex, hence the hull.
    have hsubset :
        polytope_quadratic_feasible_set a ⊆ {z : (Fin n → ℝ) | dotProduct (a i) g ≤ dotProduct z g} := by
      refine convexHull_min ?_ (convex_halfSpace_ge hlin (dotProduct (a i) g))
      intro z hz
      rcases hz with ⟨j, rfl⟩
      simpa [g] using hverts j
    exact hsubset hy


private lemma positiveDefinite_dotProduct_mulVec_swap
    {Q : positiveDefiniteMatrices n} (x y : (Fin n → ℝ)) :
    dotProduct x (Q *ᵥ y) = dotProduct y (Q *ᵥ x) := by
  calc
    dotProduct x (Q *ᵥ y) = dotProduct (Q *ᵥ x) y :=
      dotProduct_mulVec_swap_of_isHermitian Q Q.2.isHermitian x y
    _ = dotProduct y (Q *ᵥ x) := by rw [dotProduct_comm]

/-- the quadratic objective restricts to a scalar quadratic along every
line through a point. -/
lemma polytope_quadratic_objective_add_smul_direction_eq
    {Q : positiveDefiniteMatrices n} {b x d : (Fin n → ℝ)} {t : ℝ} :
    polytope_quadratic_objective Q b (x + t • d) =
      polytope_quadratic_objective Q b x +
        t * dotProduct d (Q *ᵥ x + b) +
        ((t ^ (2 : ℕ)) / 2) * dotProduct d (Q *ᵥ d) := by
  have hquad :
      dotProduct (x + t • d) (Q *ᵥ (x + t • d)) =
        dotProduct x (Q *ᵥ x) +
          2 * t * dotProduct d (Q *ᵥ x) +
          t ^ (2 : ℕ) * dotProduct d (Q *ᵥ d) := by
    -- Expand the quadratic term and identify the two mixed terms via symmetry of `Q`.
    calc
      dotProduct (x + t • d) (Q *ᵥ (x + t • d))
          = dotProduct (x + t • d) (Q *ᵥ x + t • (Q *ᵥ d)) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = dotProduct (x + t • d) (Q *ᵥ x) + dotProduct (x + t • d) (t • (Q *ᵥ d)) := by
            rw [dotProduct_add]
      _ = dotProduct x (Q *ᵥ x) + dotProduct (t • d) (Q *ᵥ x) +
            dotProduct (x + t • d) (t • (Q *ᵥ d)) := by
            rw [add_dotProduct]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            dotProduct (x + t • d) (t • (Q *ᵥ d)) := by
            simp [smul_eq_mul]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            t * dotProduct (x + t • d) (Q *ᵥ d) := by
            simp [smul_eq_mul]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            t * (dotProduct x (Q *ᵥ d) + dotProduct (t • d) (Q *ᵥ d)) := by
            rw [add_dotProduct]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            t * (dotProduct d (Q *ᵥ x) + t * dotProduct d (Q *ᵥ d)) := by
            simp [positiveDefinite_dotProduct_mulVec_swap, smul_eq_mul]
      _ = dotProduct x (Q *ᵥ x) +
            2 * t * dotProduct d (Q *ᵥ x) +
            t ^ (2 : ℕ) * dotProduct d (Q *ᵥ d) := by
            ring
  have hlin :
      dotProduct b (x + t • d) = dotProduct b x + t * dotProduct d b := by
    -- The affine term is linear along the same line.
    rw [dotProduct_add]
    simp [dotProduct_comm, smul_eq_mul]
  -- Combine the quadratic and affine expansions into the displayed scalar quadratic.
  rw [polytope_quadratic_objective_apply, polytope_quadratic_objective_apply, hquad, hlin]
  simp only [dotProduct_add, dotProduct_comm]
  ring


/-- clipping the exact quadratic ratio to `[0, 1]` minimizes the
scalar quadratic restriction on the unit interval. -/
lemma clipped_quadratic_ratio_isMinOn_unit_interval
    {α κ : ℝ} (hκ : 0 < κ) (hratio : 0 ≤ -α / κ) :
    IsMinOn (fun t : ℝ ↦ t * α + ((t ^ (2 : ℕ)) / 2) * κ)
      (Set.Icc (0 : ℝ) 1) (min (-α / κ) 1) := by
  rw [isMinOn_iff]
  intro t ht
  let r : ℝ := -α / κ
  have hr_nonneg : 0 ≤ r := by
    simpa [r] using hratio
  have hquad_rewrite (u : ℝ) :
      u * α + ((u ^ (2 : ℕ)) / 2) * κ =
        ((κ / 2) * (u - r) ^ (2 : ℕ)) - (κ / 2) * r ^ (2 : ℕ) := by
    -- Complete the square around the unconstrained minimizer `r = -α / κ`.
    dsimp [r]
    field_simp [hκ.ne']
    ring
  by_cases hr_le_one : r ≤ 1
  · -- When `r ∈ [0, 1]`, the clipped point is the true quadratic minimizer.
    rw [min_eq_left hr_le_one, hquad_rewrite, hquad_rewrite]
    have hsq : 0 ≤ (t - r) ^ (2 : ℕ) := sq_nonneg (t - r)
    have _ : 0 ≤ min r 1 := le_min hr_nonneg zero_le_one
    nlinarith [hκ]
  · -- Otherwise the interval minimizer is the right endpoint `1`.
    have hr_one_lt : 1 < r := lt_of_not_ge hr_le_one
    rw [min_eq_right (le_of_lt hr_one_lt), hquad_rewrite, hquad_rewrite]
    have ht_le_r : t ≤ r := le_trans ht.2 (le_of_lt hr_one_lt)
    have h_left : 0 ≤ r - 1 := by
      nlinarith [hr_one_lt]
    have h_right : 0 ≤ r - t := by
      nlinarith [ht_le_r]
    have hmono : r - 1 ≤ r - t := by
      nlinarith [ht.2]
    have habs : |r - 1| ≤ |r - t| := by
      rw [abs_of_nonneg h_left, abs_of_nonneg h_right]
      exact hmono
    have hsq' : (r - 1) ^ (2 : ℕ) ≤ (r - t) ^ (2 : ℕ) := (sq_le_sq).2 habs
    have hsq : (r - 1) ^ (2 : ℕ) ≤ (t - r) ^ (2 : ℕ) := by
      have hEq : (r - t) ^ (2 : ℕ) = (t - r) ^ (2 : ℕ) := by
        ring
      rwa [← hEq]
    nlinarith [hκ]

end
