module

public import ReasLib.Analysis.MetricSpace.Axioms
public import ReasLib.Analysis.MetricSpace.Discrete
public import ReasLib.Analysis.MetricSpace.Bounded
public import ReasLib.Analysis.MetricSpace.BoundedTransform
public import ReasLib.Geometry.Euclidean.GreatCircle
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.ContinuousMap.Compact

open scoped BigOperators RealInnerProductSpace

universe u

@[expose] public section Chap07
section Section01

/- Definition 7.1.1: A metric on a set `X` is a function
`d : X × X → ℝ` satisfying (i) `d x y ≥ 0` (nonnegativity),
(ii) `d x y = 0` iff `x = y` (identity of indiscernibles),
(iii) `d x y = d y x` (symmetry), and (iv)
`d x z ≤ d x y + d y z` (triangle inequality). The pair `(X, d)` is a
metric space. -/
#check (MetricAxioms : {X : Type u} → (X → X → ℝ) → Prop)

/- A mathlib `MetricSpace` structure satisfies the book's metric axioms. -/
#check (MetricAxioms.dist : ∀ {X : Type u} [MetricSpace X],
  MetricAxioms (fun x y : X => dist x y))

/- The metric axioms ensure there is a corresponding mathlib `MetricSpace`
whose distance is the given function. -/
#check (MetricAxioms.toMetricSpace : ∀ {X : Type u} {d : X → X → ℝ},
  MetricAxioms d → MetricSpace X)
#check (MetricAxioms.toMetricSpace_dist : ∀ {X : Type u} {d : X → X → ℝ}
  (h : MetricAxioms d), h.toMetricSpace.dist = d)
#check (MetricAxioms.iff_exists_metricSpace : ∀ {X : Type u} (d : X → X → ℝ),
  MetricAxioms d ↔ ∃ inst : MetricSpace X, inst.dist = d)

/- Example 7.1.2: The standard metric on `ℝ` is given by `d x y = |x - y|`,
and with this metric `ℝ` is a metric space. -/
#check (Real.dist_eq : ∀ x y : ℝ, dist x y = |x - y|)

/- Example 7.1.3: On `ℝ` we can define a nonstandard metric
`d x y = |x - y| / (|x - y| + 1)`, which is symmetric, vanishes on the
diagonal, satisfies the triangle inequality, and is bounded by `1`, so every
pair of points is at distance `< 1`. -/
#check (realNonstandardDist : ℝ → ℝ → ℝ)
#check (realNonstandardDist_metric_axioms :
  (∀ x y, 0 ≤ realNonstandardDist x y) ∧
    (∀ x, realNonstandardDist x x = 0) ∧
    (∀ x y, realNonstandardDist x y = realNonstandardDist y x) ∧
    (∀ x y z, realNonstandardDist x z ≤
      realNonstandardDist x y + realNonstandardDist y z) ∧
    (∀ x y, realNonstandardDist x y < 1))

section
variable (n : ℕ)

/- Lemma 7.1.4 (Cauchy--Schwarz inequality): For vectors
`x = (x₁, x₂, …, xₙ)` and `y = (y₁, y₂, …, yₙ)` in `ℝⁿ`,
`((∑ₖ xₖ yₖ)²) ≤ (∑ₖ xₖ²)(∑ₖ yₖ²)`. -/
#check (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) :
  ∀ x y : Fin n → ℝ, (∑ k : Fin n, x k * y k) ^ 2 ≤
    (∑ k : Fin n, (x k) ^ 2) * (∑ k : Fin n, (y k) ^ 2))

/- Example 7.1.5: The standard metric on `ℝⁿ` is
`d x y = √(∑ k, (x k - y k) ^ 2)`, and the triangle inequality follows from
the Cauchy--Schwarz inequality. -/
#check (EuclideanSpace.dist_eq (𝕜 := ℝ) (n := Fin n) :
  ∀ x y : EuclideanSpace ℝ (Fin n),
    dist x y = Real.sqrt (∑ k : Fin n, dist (x k) (y k) ^ 2))
#check (Real.dist_eq : ∀ x y : ℝ, dist x y = |x - y|)
#check (sq_abs : ∀ a : ℝ, |a| ^ 2 = a ^ 2)
#check (dist_triangle : ∀ x y z : EuclideanSpace ℝ (Fin n),
  dist x z ≤ dist x y + dist y z)

end

/- Example 7.1.6: Viewing `ℂ` as `ℝ²`, the metric is the Euclidean one, so
`dist z₁ z₂ = |z₁ - z₂|`.  The complex modulus is
`|x + iy| = √(x^2 + y^2)`, and its square is `x^2 + y^2`. -/
#check (Complex.dist_eq : ∀ z₁ z₂ : ℂ, dist z₁ z₂ = ‖z₁ - z₂‖)
#check (Complex.sq_norm : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z)
#check (Complex.normSq_apply : ∀ z : ℂ,
  Complex.normSq z = z.re * z.re + z.im * z.im)
#check (pow_two : ∀ x : ℝ, x ^ 2 = x * x)

/- Example 7.1.7: On any set with decidable equality, the discrete distance
`d x y = 1` if `x ≠ y` and `d x x = 0` defines a metric.  In finite cases
this places every distinct pair at distance `1`; for infinite sets it still
provides a genuine metric space structure. -/
#check (discreteMetric : {X : Type u} → X → X → ℝ)
#check (discreteMetric_apply : ∀ {X : Type u} (x y : X),
  discreteMetric x y = @ite ℝ (x = y) (Classical.decEq (α := X) x y) 0 1)
#check (discreteMetric_nonneg : ∀ {X : Type u} (x y : X), 0 ≤ discreteMetric x y)
#check (discreteMetric_eq_zero_iff : ∀ {X : Type u} (x y : X),
  discreteMetric x y = 0 ↔ x = y)
#check (discreteMetric_triangle : ∀ {X : Type u} (x y z : X),
  discreteMetric x z ≤ discreteMetric x y + discreteMetric y z)
#check (discreteMetric_metricAxioms : ∀ X : Type u, MetricAxioms (discreteMetric (X := X)))
#check (discreteMetricSpace : ∀ X : Type u, MetricSpace X)
#check (discreteMetricSpace_dist : ∀ {X : Type u} (x y : X),
  (discreteMetricSpace X).dist x y = discreteMetric x y)

section
variable (a b : ℝ)

/- Example 7.1.8: On the space `C([a,b], ℝ)` of continuous real-valued
functions on the interval `[a,b]`, the metric is given by
`d f g = sup_{x ∈ [a,b]} |f x - g x|`, which agrees with the uniform norm
`‖f - g‖`. Whenever we view `C([a,b], ℝ)` as a metric space, this is the
understood distance. -/
#check (dist_eq_norm : ∀ f g : ContinuousMap (Set.Icc a b) ℝ, dist f g = ‖f - g‖)

end

/- Example 7.1.9: On the unit sphere `S² ⊂ ℝ³`, the great circle distance
between two points is the angle between the lines from the origin, so if
`x = (x₁,x₂,x₃)` and `y = (y₁,y₂,y₃)`, then
`d x y = arccos (x₁ y₁ + x₂ y₂ + x₃ y₃)`.  This distance satisfies the usual
metric axioms (the triangle inequality requires more work).  On a sphere of
radius `r`, the distance scales to `r • θ`. -/
#check (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) :
  ℝ → Set (EuclideanSpace ℝ (Fin 3)))
#check (greatCircleDist :
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
#check (norm_eq_of_mem_sphere :
  ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1)
#check (greatCircleDist_eq_angle :
  ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    greatCircleDist x y = InnerProductGeometry.angle
      (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)))
#check (greatCircleDist_triangle :
  ∀ x y z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    greatCircleDist x z ≤ greatCircleDist x y + greatCircleDist y z)
#check (greatCircleDist_metric_axioms :
  (∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, 0 ≤ greatCircleDist x y) ∧
    (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, greatCircleDist x x = 0) ∧
    (∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      greatCircleDist x y = greatCircleDist y x) ∧
    (∀ x y z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      greatCircleDist x z ≤ greatCircleDist x y + greatCircleDist y z))

/- Scaling the great circle distance to a sphere of radius `r` by multiplying
the angular separation by `r`. -/
#check (greatCircleDistOfRadius : ∀ r : ℝ,
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r →
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r → ℝ)

section
variable {X : Type u} [MetricSpace X] (Y : Set X)

/- Proposition 7.1.10: For a metric space `(X, d)` and subset `Y ⊆ X`, the
restriction of the distance function to `Y × Y` defines a metric on `Y`. -/
#check (Subtype.metricSpace (p := fun x : X => x ∈ Y) : MetricSpace {x : X // x ∈ Y})

/- Definition 7.1.11: For a metric space `(X, d)` and subset `Y ⊆ X`, the
restriction of `d` to `Y × Y` endows `Y` with the subspace metric. -/
#check (Subtype.metricSpace (p := fun x : X => x ∈ Y) : MetricSpace {x : X // x ∈ Y})

/- The subspace metric agrees with the standard metric structure that `mathlib`
provides on the subtype `Y`. Both presentations use this canonical construction. -/

/- Definition 7.1.12: In a metric space `(X, d)`, a subset `S ⊆ X` is bounded
if there exists a point `p` and real number `B` with `dist p x ≤ B` for every
`x ∈ S`. The space itself is bounded when its entire underlying set is
bounded. -/
#check (Metric.HasBoundedCenter (X := X) : Set X → Prop)
#check (Metric.HasBoundedCenter (X := X) Set.univ : Prop)

/- The book's boundedness agrees with the standard bornological notion in a
nonempty metric space. -/
#check (Metric.hasBoundedCenter_iff_isBounded (X := X) :
  ∀ [Nonempty X] (S : Set X), Metric.HasBoundedCenter S ↔ Bornology.IsBounded S)

end

end Section01
end Chap07
