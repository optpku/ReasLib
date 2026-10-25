/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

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
  · simpa only [ContinuousLinearMap.fderiv] using
      (fderiv_comp_fderivWithin x0
        (LinearMap.toContinuousLinearMap T).differentiableAt hf hUnique)
