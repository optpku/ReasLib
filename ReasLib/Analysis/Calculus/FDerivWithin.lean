/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Selected Fréchet derivatives within a set

The selected within-set derivative equals any unique derivative witness, and is
zero whenever zero is a witness. For Euclidean spaces, postcomposition with a
linear map preserves within-set differentiability. The selected derivative obeys
the chain rule at a point of unique differentiation, when the original map has
zero as a derivative witness, or when derivative witnesses for the composite
are unique.
-/

@[expose] public section

/-- A within-derivative witness equals the selected within derivative when every two
within-derivative witnesses for the function at that set and point are equal. -/
theorem HasFDerivWithinAt.fderivWithin_of_unique
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {L : X →L[ℝ] Y} {s : Set X} {x : X}
    (h : HasFDerivWithinAt f L s x)
    (hUnique : ∀ L1 L2 : X →L[ℝ] Y,
      HasFDerivWithinAt f L1 s x → HasFDerivWithinAt f L2 s x → L1 = L2) :
    fderivWithin ℝ f s x = L := by
  exact hUnique _ _ h.differentiableWithinAt.hasFDerivWithinAt h

/-- The selected within derivative is zero whenever zero is a within-derivative witness. -/
theorem HasFDerivWithinAt.fderivWithin_eq_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {s : Set X} {x : X}
    (h : HasFDerivWithinAt f (0 : X →L[ℝ] Y) s x) :
    fderivWithin ℝ f s x = 0 := by
  simp [fderivWithin, h]

/-- Composing a within-differentiable map between real Euclidean spaces with an algebraic
linear map preserves within differentiability. At a point of unique differentiation, the
selected derivative is the composition with the continuous realization of the linear map. -/
theorem LinearMap.differentiableWithinAt_comp_and_fderivWithin
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hx0 : x0 ∈ E)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 ∧
      fderivWithin ℝ (fun x => T (f x)) E x0 =
        (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  let _ := hx0
  refine ⟨?_, ?_⟩
  · exact (LinearMap.toContinuousLinearMap T).differentiableAt.comp_differentiableWithinAt
      x0 hf
  · simpa only [ContinuousLinearMap.fderiv] using!
      (fderiv_comp_fderivWithin x0
        (LinearMap.toContinuousLinearMap T).differentiableAt hf hUnique)

/-- Postcomposition with a linear map preserves within differentiability in Euclidean
spaces. The selected within derivative is the continuous realization of the linear map
composed with the selected input derivative if zero is an input within-derivative
witness or if the output within-derivative witnesses are unique. -/
theorem LinearMap.comp_of_zero_or_unique
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hZeroOrCanonicity :
      HasFDerivWithinAt f
        (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) E x0 ∨
      (∀ L1 L2 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasFDerivWithinAt (fun x => T (f x)) L1 E x0 →
        HasFDerivWithinAt (fun x => T (f x)) L2 E x0 →
        L1 = L2)) :
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 ∧
      fderivWithin ℝ (fun x => T (f x)) E x0 =
        (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0) := by
  have hComp : HasFDerivWithinAt (fun x => T (f x))
      ((LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0)) E x0 :=
    (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasFDerivWithinAt x0
      hf.hasFDerivWithinAt
  refine ⟨hComp.differentiableWithinAt, ?_⟩
  rcases hZeroOrCanonicity with hZero | hUnique
  · have hCompZero :=
      (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasFDerivWithinAt x0 hZero
    rw [ContinuousLinearMap.comp_zero] at hCompZero
    have hSelectedZero : fderivWithin ℝ (fun x => T (f x)) E x0 = 0 :=
      hCompZero.fderivWithin_eq_zero
    rw [hSelectedZero, hZero.fderivWithin_eq_zero,
      ContinuousLinearMap.comp_zero]
  · exact hComp.fderivWithin_of_unique hUnique
