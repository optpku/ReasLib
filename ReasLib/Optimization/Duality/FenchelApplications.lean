/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Affine
public import ReasLib.Analysis.Convex.PartialQuadratic
public import ReasLib.Combinatorics.Digraph.Flow
public import ReasLib.Optimization.Duality.FenchelConstraints
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Applications of constrained Fenchel duality

This module gives the Fenchel conjugate of a translated and linearly tilted
objective. It also applies orthant Fenchel duality to partial affine and
partial quadratic objectives with Tucker representations of the objective
and its conjugate. These representations encode feasibility by coordinatewise
nonnegativity of an affine map.

For a finite directed graph, minimizing a proper closed convex function on
the cycle space is dual to minimizing its conjugate on the tension space.
A feasible point in the relative interior of either effective domain makes
the two infima negatives of each other and gives attainment on the opposite
side.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), the source for the
  credited ReasBook project.
-/

@[expose] public section

open scoped Topology Pointwise

/-- A translated objective obtained by shifting the argument of an extended-real function and
subtracting a linear tilt. -/
noncomputable def translatedTiltedFenchelFunction {n : ℕ}
    (h : (Fin n → ℝ) → EReal) (z zStar : Fin n → ℝ) : (Fin n → ℝ) → EReal :=
  fun x => h (z + x) - ((dotProduct zStar x : ℝ) : EReal)

/-- The Fenchel conjugate of a translated and linearly tilted objective, expressed through the
conjugate of the original function. -/
theorem ERealConvex.fenchelConjugate_translatedTiltedFunction {n : ℕ}
    (h : (Fin n → ℝ) → EReal) (z zStar : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (translatedTiltedFenchelFunction h z zStar) =
      fun xStar =>
        ERealConvex.fenchelConjugate h (zStar + xStar) -
          ((dotProduct z xStar : ℝ) : EReal) -
          ((dotProduct z zStar : ℝ) : EReal) := by
  have hfun : translatedTiltedFenchelFunction h z zStar =
      (fun x => -((dotProduct zStar x : ℝ) : EReal) + h (z + x)) := by
    funext x
    simp [translatedTiltedFenchelFunction, sub_eq_add_neg, add_comm]
  rw [hfun]
  have hAffine :=
    (fenchelConjugate_affineTransform (n := n) (h := h)
      (A := LinearEquiv.refl ℝ (Fin n → ℝ))
      (AStar := LinearEquiv.refl ℝ (Fin n → ℝ))
      (hAStar := by
        intro x y
        simp)
      (a := -z) (aStar := -zStar) (α := 0))
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
    dotProduct_comm, dotProduct_add, dotProduct_neg, EReal.coe_add, EReal.coe_neg] using
    hAffine

/-- An extended-real function that agrees with an affine map on an affine subspace and is top
outside that subspace. -/
def IsPartialAffineConvexFunction (n : ℕ) (f : (Fin n → ℝ) → EReal) : Prop :=
  ∃ (S : AffineSubspace ℝ (Fin n → ℝ)) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ),
    (∀ x ∈ (S : Set (Fin n → ℝ)), f x = (g x : EReal)) ∧
      ∀ x ∉ (S : Set (Fin n → ℝ)), f x = (⊤ : EReal)

/-- Explicit affine data representing a partial-affine program over coordinatewise nonnegative
constraints. -/
structure AffineTuckerRepresentation (n : ℕ) (f : (Fin n → ℝ) → EReal) where
  auxDim : ℕ
  encode : (Fin n → ℝ) →ₗ[ℝ] (Fin auxDim → ℝ)
  rhs : Fin auxDim → ℝ
  objective : (Fin n → ℝ) →ᵃ[ℝ] ℝ
  representation :
    ∀ x : Fin n → ℝ,
      f x =
        (open scoped Classical in if ∀ i : Fin auxDim, 0 ≤ encode x i + rhs i then
          ((objective x : ℝ) : EReal)
        else
          (⊤ : EReal))

/-- The feasible points whose encoded coordinates satisfy the affine right-hand-side
nonnegativity constraints. -/
def AffineTuckerRepresentation.feasibleSet {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (R : AffineTuckerRepresentation n f) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin R.auxDim, 0 ≤ R.encode x i + R.rhs i}

/-- Explicit quadratic data representing an objective over coordinatewise nonnegative
constraints. -/
structure QuadraticTuckerRepresentation (n : ℕ) (f : (Fin n → ℝ) → EReal) where
  auxDim : ℕ
  encode : (Fin n → ℝ) →ₗ[ℝ] (Fin auxDim → ℝ)
  rhs : Fin auxDim → ℝ
  quadraticPart : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  linearPart : Fin n → ℝ
  constantPart : ℝ
  representation :
    ∀ x : Fin n → ℝ,
      f x =
        (open scoped Classical in if ∀ i : Fin auxDim, 0 ≤ encode x i + rhs i then
          ((dotProduct x (quadraticPart x) / 2 + dotProduct linearPart x + constantPart : ℝ) :
            EReal)
        else
          (⊤ : EReal))

/-- The points satisfying the encoded nonnegativity constraints. -/
def QuadraticTuckerRepresentation.feasibleSet {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (R : QuadraticTuckerRepresentation n f) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin R.auxDim, 0 ≤ R.encode x i + R.rhs i}

namespace ERealConvex

/-- Orthant Fenchel duality with affine Tucker representations of the objective and its
conjugate. -/
def LinearProgrammingFenchelDuality {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  Nonempty (AffineTuckerRepresentation n f) ∧
    Nonempty (AffineTuckerRepresentation n (fenchelConjugate f)) ∧
      OrthantFenchelDuality (n := n) f

/-- Orthant Fenchel duality with quadratic Tucker representations of the objective and its
conjugate. -/
def QuadraticProgrammingFenchelDuality {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  Nonempty (QuadraticTuckerRepresentation n f) ∧
    Nonempty (QuadraticTuckerRepresentation n (fenchelConjugate f)) ∧
      OrthantFenchelDuality (n := n) f

/-- Duality and cross-attainment for minimizing a function on the cycle space
and its Fenchel conjugate on the tension space. -/
def CycleTensionFenchelDuality {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (G : FiniteDirectedGraph n) : Prop :=
  let cycleSpace := G.cycleSpace
  let tensionSpace := G.tensionSpace
  let primal : EReal :=
    ⨅ x, f x + extendedIndicator (cycleSpace : Set (Fin n → ℝ)) x
  let dual : EReal :=
    ⨅ xStar, fenchelConjugate f xStar + extendedIndicator tensionSpace xStar
  ((((∃ x : Fin n → ℝ,
          x ∈ (cycleSpace : Set (Fin n → ℝ)) ∧
            x ∈ euclideanRelativeInterior_fin n
              (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) ∨
        ∃ xStar : Fin n → ℝ,
          xStar ∈ tensionSpace ∧
            xStar ∈ euclideanRelativeInterior_fin n
              (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f))) →
      primal = -dual) ∧
    ((∃ x : Fin n → ℝ,
        x ∈ (cycleSpace : Set (Fin n → ℝ)) ∧
          x ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) →
      ∃ xStar : Fin n → ℝ,
        xStar ∈ tensionSpace ∧ dual = fenchelConjugate f xStar) ∧
    ((∃ xStar : Fin n → ℝ,
        xStar ∈ tensionSpace ∧
          xStar ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f))) →
      ∃ x : Fin n → ℝ, x ∈ (cycleSpace : Set (Fin n → ℝ)) ∧ primal = f x))

/-- Applications of constrained Fenchel duality to affine and quadratic programs,
and to optimization over graph cycles and tensions. -/
theorem fenchelDuality_applications {n : ℕ}
    (f : (Fin n → ℝ) → EReal) :
    (IsPartialAffineConvexFunction n f →
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f →
      ERealFunction.ClosedConvexFunction f →
      Nonempty (AffineTuckerRepresentation n f) →
      Nonempty (AffineTuckerRepresentation n (fenchelConjugate f)) →
      LinearProgrammingFenchelDuality (n := n) f) ∧
    (IsPartialQuadraticConvexFunction n f →
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f →
      ERealFunction.ClosedConvexFunction f →
      Nonempty (QuadraticTuckerRepresentation n f) →
      Nonempty (QuadraticTuckerRepresentation n (fenchelConjugate f)) →
      QuadraticProgrammingFenchelDuality (n := n) f) ∧
    (∀ G : FiniteDirectedGraph n,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f →
      ERealFunction.ClosedConvexFunction f →
      SubspaceFenchelDuality (n := n) f (G.cycleSpace) ∧
        CycleTensionFenchelDuality (n := n) f G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ hproper hclosed hfTucker hfStarTucker
    exact ⟨hfTucker, hfStarTucker, fenchelDuality_orthant f hproper hclosed⟩
  · intro _ hproper hclosed hfTucker hfStarTucker
    exact ⟨hfTucker, hfStarTucker, fenchelDuality_orthant f hproper hclosed⟩
  · intro G hproper hclosed
    have h := fenchelDuality_subspace f hproper hclosed G.cycleSpace
    exact ⟨h, h.1, h.2.1, h.2.2.1⟩

end ERealConvex
