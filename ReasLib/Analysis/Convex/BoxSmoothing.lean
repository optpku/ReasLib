module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.RegularizedMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Analysis.Convex.BoxSmoothing

universe u v

variable {ι : Type v}
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual box `Q₂` consists of Euclidean vectors whose coordinates have absolute
value at most one. Taking `ι = Fin m` gives the box in `ℝ^m`. -/
def dualBox : Set (EuclideanSpace ℝ ι) :=
  {u | ∀ j : ι, |u j| ≤ (1 : ℝ)}

/-- Membership in the dual box is equivalent to the coordinatewise bound `|uⱼ| ≤ 1`. -/
@[simp] theorem mem_dualBox_iff {u : EuclideanSpace ℝ ι} :
    u ∈ dualBox ↔ ∀ j : ι, |u j| ≤ (1 : ℝ) :=
  Iff.rfl

section

variable [Fintype ι]

/-- The weighted quadratic prox-function `d₂(u) = (1 / 2) * ∑ⱼ ‖aⱼ‖ * (uⱼ)^2`
attached to the finite family of continuous linear functionals `a`. -/
def proxFunction (a : ι → StrongDual ℝ E) : EuclideanSpace ℝ ι → ℝ :=
  fun u ↦ (1 / 2 : ℝ) * ∑ j : ι, ‖a j‖ * (u j) ^ (2 : ℕ)

/-- The value of the quadratic prox-function is half the sum of the squared coordinates,
each weighted by the norm of the corresponding row functional. -/
@[simp] theorem proxFunction_apply (a : ι → StrongDual ℝ E) (u : EuclideanSpace ℝ ι) :
    proxFunction a u = (1 / 2 : ℝ) * ∑ j : ι, ‖a j‖ * (u j) ^ (2 : ℕ) :=
  rfl

/-- The affine offset penalty `u ↦ ∑ⱼ bⱼ uⱼ` pairs the offsets `b` with the dual vector. -/
def offsetPenalty (b : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι → ℝ :=
  fun u ↦ ∑ j : ι, b j * u j

/-- The finite row family `a` defines the continuous linear map
`x ↦ (u ↦ ∑ⱼ aⱼ(x) uⱼ)` into the strong dual of the Euclidean coordinate space. -/
def rowMap (a : ι → StrongDual ℝ E) : E →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι) :=
  ∑ j : ι, (a j).smulRight (EuclideanSpace.proj j)

/-- Pairing `rowMap a x` with `u` gives the sum of the row evaluations weighted by
the coordinates of `u`. -/
@[simp] theorem rowMap_apply (a : ι → StrongDual ℝ E) (x : E) (u : EuclideanSpace ℝ ι) :
    rowMap a x u = ∑ j : ι, a j x * u j := by
  simp only [rowMap, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]

/-- The regularized maximand at `x` and `u` is the coordinate pairing of the
row evaluations minus the offsets with `u`, less `μ * proxFunction a u`. -/
@[simp] theorem maximand_apply
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ})
    (x : E) (u : EuclideanSpace ℝ ι) :
    smoothedPrimalObjectiveMaximand (rowMap a) (offsetPenalty b) (proxFunction a) (μ : ℝ) x u =
      (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u := by
  rw [smoothedPrimalObjectiveMaximand, rowMap_apply, offsetPenalty]
  calc
    (∑ j : ι, a j x * u j) - ∑ j : ι, b j * u j - (μ : ℝ) * proxFunction a u
        = (∑ j : ι, (a j x * u j - b j * u j)) - (μ : ℝ) * proxFunction a u := by
            rw [← Finset.sum_sub_distrib]
    _ = (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- For finite rows `a`, Euclidean offsets `b` and a positive parameter `μ`,
the box-smoothed objective is the supremum over the dual unit box of the offset
row pairing penalized by `μ` times the row-norm-weighted quadratic prox-function. -/
abbrev objective
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}) : E → ℝ :=
  smoothedPrimalObjective (rowMap a) dualBox 0 (offsetPenalty b) (proxFunction a) (μ : ℝ)

/-- The box-smoothed objective is the regularized primal objective with the row map,
dual unit box, zero primal term, offset penalty and weighted quadratic prox-function. -/
theorem objective_def
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}) :
    objective a b μ =
      smoothedPrimalObjective (rowMap a) dualBox 0 (offsetPenalty b) (proxFunction a) (μ : ℝ) :=
  rfl

/-- The value at `x` is the supremum over the dual box of the coordinate sum
`∑ⱼ (aⱼ(x) - bⱼ) uⱼ` minus the quadratic penalty `μ * proxFunction a u`. -/
@[simp] theorem objective_apply
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}) (x : E) :
    objective a b μ x =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u) '' dualBox) := by
  rw [objective_def, smoothedPrimalObjective_apply, Pi.zero_apply, zero_add]
  exact congrArg (fun f : EuclideanSpace ℝ ι → ℝ ↦ sSup (f '' dualBox))
    (funext (maximand_apply a b μ x))

end

end ReasLib.Analysis.Convex.BoxSmoothing
