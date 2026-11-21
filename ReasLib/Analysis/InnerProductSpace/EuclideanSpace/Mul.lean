module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace EuclideanSpace

universe u v

/-- `EuclideanSpace 𝕜 ι` inherits the canonical pointwise multiplication from
`ι → 𝕜`. -/
instance instMul {𝕜 : Type u} {ι : Type v} [Mul 𝕜] : Mul (EuclideanSpace 𝕜 ι) :=
  (WithLp.equiv 2 (ι → 𝕜)).mul

/-- The coordinate function of a product of Euclidean vectors is the pointwise
product of their coordinate functions. -/
@[simp] theorem ofLp_mul {𝕜 : Type u} {ι : Type v} [Mul 𝕜]
    (u v : EuclideanSpace 𝕜 ι) : (u * v).ofLp = u.ofLp * v.ofLp :=
  rfl

/-- On a finite index type, multiplication by a fixed real Euclidean vector
can be moved from the second argument of the inner product to the first. -/
theorem inner_pointwiseMul_right {ι : Type u} [Fintype ι]
    (x u v : EuclideanSpace ℝ ι) :
    inner ℝ x (u * v) = inner ℝ (u * x) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_assoc, mul_comm]

end EuclideanSpace
