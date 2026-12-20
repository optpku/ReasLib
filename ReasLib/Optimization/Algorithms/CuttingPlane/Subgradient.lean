/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.SampledAffineMinorant.Basic
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Optimization.Constraints.Polyhedron

/-!
# Subgradient cutting-plane runs

A run on a polyhedral feasible set samples the convex objective and one subgradient
at each iterate. Each sample defines an affine minorant. The stage linear program
maximizes an auxiliary value constrained to lie below all the minorants sampled so
far. The run records this value and a feasible point attaining it as the next iterate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine minorant of `f` at `x` determined by the chosen subgradient `g`. -/
def cuttingPlaneAffineMinorant
    (f : E → ℝ) (x g y : E) : ℝ :=
  f x + inner ℝ g (y - x)

/-- Unfolding `cuttingPlaneAffineMinorant f x g y` gives the affine cut
`f(x) + ⟪g, y - x⟫`. -/
theorem cuttingPlaneAffineMinorant_apply
    (f : E → ℝ) (x g y : E) :
    cuttingPlaneAffineMinorant f x g y = f x + inner ℝ g (y - x) :=
  rfl

/-- The pointwise cut agrees with evaluation of the affine map sampled at `x`
with value `f x` and slope `g`. -/
theorem cuttingPlaneAffineMinorant_eq_sampled
    (f : E → ℝ) (x g y : E) :
    cuttingPlaneAffineMinorant f x g y = sampledAffineMinorant x g (f x) y :=
  (sampledAffineMinorant_apply x g y (f x)).symm

/-- The feasible region of the cutting-plane linear program at stage `k`: the pair
`(v, y)` has `y ∈ S`, and `v` lies below every affine cut generated from the previous iterates
`x_i` and chosen subgradients `g_i` for `1 ≤ i ≤ k`. -/
def cuttingPlaneSubproblemFeasibleSet
    (f : E → ℝ) (S : Set E) (x g : ℕ → E) (k : ℕ) :
    Set (ℝ × E) :=
  {p |
    p.2 ∈ S ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        p.1 ≤ cuttingPlaneAffineMinorant f (x i) (g i) p.2}

/-- Membership in `cuttingPlaneSubproblemFeasibleSet f S x g k` is exactly the cutting-plane LP
constraint system for the pair `(v, y)`. -/
theorem mem_cuttingPlaneSubproblemFeasibleSet_iff
    (f : E → ℝ) (S : Set E) (x g : ℕ → E) (k : ℕ)
    (v : ℝ) (y : E) :
    (v, y) ∈ cuttingPlaneSubproblemFeasibleSet f S x g k ↔
      y ∈ S ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          v ≤ cuttingPlaneAffineMinorant f (x i) (g i) y :=
  Iff.rfl

/-- `isCuttingPlaneSubproblemSolution f S x g k v y` means that `(v, y)` is feasible for the
cutting-plane linear program at stage `k` and maximizes `v` on the feasible set cut out by the first
`k` subgradient affine minorants over `S`. The objective is the first projection `Prod.fst`. -/
def isCuttingPlaneSubproblemSolution
    (f : E → ℝ) (S : Set E) (x g : ℕ → E) (k : ℕ)
    (v : ℝ) (y : E) :
    Prop :=
  (v, y) ∈ cuttingPlaneSubproblemFeasibleSet f S x g k ∧
    IsMaxOn Prod.fst
      (cuttingPlaneSubproblemFeasibleSet f S x g k)
      (v, y)

/-- A cutting-plane subproblem solution is feasible and maximizes `Prod.fst` on the
same feasible region. -/
theorem isCuttingPlaneSubproblemSolution_iff
    (f : E → ℝ) (S : Set E) (x g : ℕ → E) (k : ℕ)
    (v : ℝ) (y : E) :
    isCuttingPlaneSubproblemSolution f S x g k v y ↔
      (v, y) ∈ cuttingPlaneSubproblemFeasibleSet f S x g k ∧
        IsMaxOn Prod.fst
          (cuttingPlaneSubproblemFeasibleSet f S x g k)
          (v, y) :=
  Iff.rfl

end

variable {n : ℕ}

/-- A cutting-plane run for a convex objective `f : ℝ^n → ℝ` on a polyhedral set `S`
starts at `x₁ ∈ S`. At each stage `k ≥ 1` it chooses a subgradient vector `g_k ∈ ∂ f(x_k)`
and records the lower-model value `v_(k+1)` and next iterate `x_(k+1)` by solving the
linear program over the first `k` affine cuts. -/
structure CuttingPlaneMethod (n : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  feasibleSet : Set (EuclideanSpace ℝ (Fin n))
  objective_convex : ConvexOn ℝ Set.univ objective
  feasibleSet_polyhedral : feasibleSet.IsPolyhedral
  initialPoint : EuclideanSpace ℝ (Fin n)
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  subgradient : ℕ → EuclideanSpace ℝ (Fin n)
  lowerValue : ℕ → ℝ
  iterate_one : iterate 1 = initialPoint
  initialPoint_mem : initialPoint ∈ feasibleSet
  subgradient_mem {k : ℕ} (hk : 1 ≤ k) :
    subgradient k ∈ innerProductSubdifferentialAt objective (iterate k)
  linearProgram_step {k : ℕ} (hk : 1 ≤ k) :
    isCuttingPlaneSubproblemSolution
      objective
      feasibleSet
      iterate
      subgradient
      k
      (lowerValue (k + 1))
      (iterate (k + 1))

namespace CuttingPlaneMethod

/-- The iterate `x_k` of the cutting-plane run at stage `k`. -/
def iterateValue (method : CuttingPlaneMethod n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  method.iterate k

/-- Evaluating the iterate accessor at `k` returns the `k`th term of the iterate sequence. -/
theorem iterateValue_eq (method : CuttingPlaneMethod n) (k : ℕ) :
    method.iterateValue k = method.iterate k :=
  rfl

/-- The solution pair recorded at stage `k` is `(v_(k+1), x_(k+1))`. -/
def solutionPairAt (method : CuttingPlaneMethod n) (k : ℕ) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (method.lowerValue (k + 1), method.iterate (k + 1))

/-- Unfolding `method.solutionPairAt k` gives the recorded solution pair
`(v_(k+1), x_(k+1))`. -/
theorem solutionPairAt_eq
    (method : CuttingPlaneMethod n) (k : ℕ) :
    method.solutionPairAt k = (method.lowerValue (k + 1), method.iterate (k + 1)) :=
  rfl

/-- At every stage `k ≥ 1`, the chosen vector `g_k` is a Euclidean subgradient of
`method.objective` at the iterate `x_k`. -/
theorem subgradient_mem_at
    (method : CuttingPlaneMethod n) {k : ℕ} (hk : 1 ≤ k) :
    method.subgradient k ∈ innerProductSubdifferentialAt method.objective (method.iterate k) :=
  method.subgradient_mem hk

/-- If `k ≥ 1`, the recorded pair `(v_(k+1), x_(k+1))` solves the cutting-plane linear
program determined by the first `k` affine cuts. -/
theorem linearProgram_step_at
    (method : CuttingPlaneMethod n) {k : ℕ} (hk : 1 ≤ k) :
    isCuttingPlaneSubproblemSolution
      method.objective
      method.feasibleSet
      method.iterate
      method.subgradient
      k
      (method.lowerValue (k + 1))
      (method.iterate (k + 1)) :=
  method.linearProgram_step hk

/-- If `k ≥ 1`, the next iterate `x_(k+1)` remains in the feasible set `S`. -/
theorem iterate_succ_mem_feasibleSet
    (method : CuttingPlaneMethod n) {k : ℕ} (hk : 1 ≤ k) :
    method.iterate (k + 1) ∈ method.feasibleSet :=
  (method.linearProgram_step_at hk).1.1

/-- The optimal value `f*` of a cutting-plane method is the infimum of the objective on its
feasible set `S`. -/
def optimalValue (method : CuttingPlaneMethod n) : ℝ :=
  sInf (method.objective '' method.feasibleSet)

/-- Unfolding `method.optimalValue` gives `f* = inf_{x ∈ S} f(x)`. -/
theorem optimalValue_eq_sInf_image
    (method : CuttingPlaneMethod n) :
    method.optimalValue = sInf (method.objective '' method.feasibleSet) :=
  rfl

end CuttingPlaneMethod
