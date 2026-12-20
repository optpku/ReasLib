/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM.ImageReduction
public import ReasLib.Optimization.Algorithms.ADMM.Trajectory
public import ReasLib.Optimization.Algorithms.ADMM.ReducedTrajectory
public import ReasLib.Optimization.Proximal.Coordinate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Image reduction of exact ADMM trajectories

For the constraint `A x + B y = b`, the reduced trajectory uses the images
`A x` and `B y - b` and divides the multiplier by the penalty parameter `β`.
An original KKT point induces a reduced KKT point, and the reduced optimal
value is the original optimal value divided by `β`.

At each attained block update, the original objective, its fiber infimum,
and the Fenchel biconjugate of the fiber infimum agree at the corresponding
points. The supporting subgradients give the proximal updates in image
space. Together with the scaled multiplier recurrence, these updates define
`ADMM.FiniteMemory.ReducedTrajectory.ofOriginal`.
-/

@[expose] public section

namespace ADMM.Problem

/-- For an exact positive-parameter trajectory of a closed proper convex
problem with a KKT point, the reduced first objective is closed proper convex. -/
theorem reducedFirst_isClosedProperConvex {n₁ n₂ m : ℕ}
    (P : Problem n₁ n₂ m) (hf : ADMM.IsClosedProperConvex P.f)
    (hg : ADMM.IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    ADMM.IsClosedProperConvex (P.reduced β).f := by
  obtain ⟨x, y, multiplier, h⟩ := hKKT
  -- One original KKT support plane proves regularity of the first reduced objective.
  exact (Problem.IsKKT.reducedBundle h hβ).2.1

/-- For an exact positive-parameter trajectory of a closed proper convex
problem with a KKT point, the reduced second objective is closed proper convex. -/
theorem reducedSecond_isClosedProperConvex {n₁ n₂ m : ℕ}
    (P : Problem n₁ n₂ m) (hf : ADMM.IsClosedProperConvex P.f)
    (hg : ADMM.IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    ADMM.IsClosedProperConvex (P.reduced β).g := by
  obtain ⟨x, y, multiplier, h⟩ := hKKT
  -- The affine-image support plane gives the second regularity projection.
  exact (Problem.IsKKT.reducedBundle h hβ).2.2.1

/-- A closed proper convex problem with an original KKT point induces a KKT
point for its image reduction along every exact positive-parameter trajectory. -/
theorem reduced_exists_kkt {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : ADMM.IsClosedProperConvex P.f) (hg : ADMM.IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    ∃ q v u, (P.reduced β).IsKKT q v u := by
  obtain ⟨x, y, multiplier, h⟩ := hKKT
  -- Use the image coordinates and scaled multiplier from the reduced bundle.
  exact ⟨P.A.mulVec x, P.B.mulVec y - P.b, β⁻¹ • multiplier,
    (Problem.IsKKT.reducedBundle h hβ).1⟩

/-- The image-reduced optimal value is the original optimal value divided by
the positive penalty parameter. -/
theorem reduced_optimalValue {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : ADMM.IsClosedProperConvex P.f) (hg : ADMM.IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    (P.reduced β).optimalValue = P.optimalValue / (β : EReal) := by
  obtain ⟨x, y, multiplier, h⟩ := hKKT
  -- Both KKT pairs attain their defining infima, leaving only positive scaling.
  exact (Problem.IsKKT.reducedBundle h hβ).2.2.2.2.2

end ADMM.Problem

namespace ADMM.Trajectory

private lemma firstBlockSubgradient {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) {β γ : ℝ} (hβ : 0 < β)
    (z : Trajectory P β γ) (k : ℕ) :
    IsSubgradientAt P.f
      (-P.A.transpose.mulVec (z.multiplier k + β •
        (P.A.mulVec (z.x (k + 1)) + (P.B.mulVec (z.y k) - P.b)))) (z.x (k + 1)) := by
  have hminimum : IsFiniteMinimizer
      (fun w ↦ P.f w +
        dotProduct (z.multiplier k) (P.A.mulVec w + (P.B.mulVec (z.y k) - P.b)) +
        (((β / 2) * dotProduct
          (P.A.mulVec w + (P.B.mulVec (z.y k) - P.b))
          (P.A.mulVec w + (P.B.mulVec (z.y k) - P.b)) : ℝ) : EReal))
      (z.x (k + 1)) := by
    have hobjective : P.firstBlockObjective β (z.multiplier k) (z.y k) =
        (fun w ↦ P.f w +
          dotProduct (z.multiplier k) (P.A.mulVec w + (P.B.mulVec (z.y k) - P.b)) +
          (((β / 2) * dotProduct
            (P.A.mulVec w + (P.B.mulVec (z.y k) - P.b))
            (P.A.mulVec w + (P.B.mulVec (z.y k) - P.b)) : ℝ) : EReal)) := by
      funext w
      rw [Problem.firstBlockObjective_apply, add_sub_assoc]
    rw [← hobjective]
    exact z.firstMinimizes k
  exact isSubgradientAtOfAugmentedMinimizer hf P.A
    (P.B.mulVec (z.y k) - P.b) (z.multiplier k) hβ (z.x (k + 1)) hminimum

private lemma secondBlockSubgradient {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hg : IsClosedProperConvex P.g) {β γ : ℝ} (hβ : 0 < β)
    (z : Trajectory P β γ) (k : ℕ) :
    IsSubgradientAt P.g
      (-P.B.transpose.mulVec (z.multiplier k + β •
        (P.B.mulVec (z.y (k + 1)) + (P.A.mulVec (z.x (k + 1)) - P.b)))) (z.y (k + 1)) := by
  have hminimum : IsFiniteMinimizer
      (fun w ↦ P.g w +
        dotProduct (z.multiplier k) (P.B.mulVec w + (P.A.mulVec (z.x (k + 1)) - P.b)) +
        (((β / 2) * dotProduct
          (P.B.mulVec w + (P.A.mulVec (z.x (k + 1)) - P.b))
          (P.B.mulVec w + (P.A.mulVec (z.x (k + 1)) - P.b)) : ℝ) : EReal))
      (z.y (k + 1)) := by
    have hresidual (w : Fin n₂ → ℝ) :
        P.A.mulVec (z.x (k + 1)) + P.B.mulVec w - P.b =
          P.B.mulVec w + (P.A.mulVec (z.x (k + 1)) - P.b) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hobjective : P.secondBlockObjective β (z.multiplier k) (z.x (k + 1)) =
        (fun w ↦ P.g w +
          dotProduct (z.multiplier k) (P.B.mulVec w + (P.A.mulVec (z.x (k + 1)) - P.b)) +
          (((β / 2) * dotProduct
            (P.B.mulVec w + (P.A.mulVec (z.x (k + 1)) - P.b))
            (P.B.mulVec w + (P.A.mulVec (z.x (k + 1)) - P.b)) : ℝ) : EReal)) := by
      funext w
      rw [Problem.secondBlockObjective_apply, hresidual]
    rw [← hobjective]
    exact z.secondMinimizes k
  exact isSubgradientAtOfAugmentedMinimizer hg P.B
    (P.A.mulVec (z.x (k + 1)) - P.b) (z.multiplier k) hβ (z.y (k + 1)) hminimum

/-- The unscaled trajectory updates have original-space subgradients. -/
lemma original_graph_laws {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    {β γ : ℝ} (hβ : 0 < β) (z : Trajectory P β γ) (k : ℕ) :
    IsSubgradientAt P.f
      (-P.A.transpose.mulVec (z.multiplier k + β •
        (P.A.mulVec (z.x (k + 1)) + (P.B.mulVec (z.y k) - P.b)))) (z.x (k + 1)) ∧
    IsSubgradientAt P.g
      (-P.B.transpose.mulVec (z.multiplier k + β •
        (P.A.mulVec (z.x (k + 1)) + (P.B.mulVec (z.y (k + 1)) - P.b)))) (z.y (k + 1)) := by
  refine ⟨firstBlockSubgradient P hf hβ z k, ?_⟩
  have hres : P.B.mulVec (z.y (k + 1)) + (P.A.mulVec (z.x (k + 1)) - P.b) =
      P.A.mulVec (z.x (k + 1)) + (P.B.mulVec (z.y (k + 1)) - P.b) := by abel
  simpa only [hres] using secondBlockSubgradient P hg hβ z k

/-- A first-block update carries the touching fiber values and the reduced
supporting normal in proximal center-minus-point form. -/
private lemma firstImageSupport {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) {β γ : ℝ} (hβ : 0 < β)
    (z : Trajectory P β γ) (k : ℕ) :
    ImageReduction.fiberInf P.f P.A (P.A.mulVec (z.x (k + 1))) =
        ERealConvex.fenchelBiconjugate (ImageReduction.fiberInf P.f P.A)
          (P.A.mulVec (z.x (k + 1))) ∧
      ERealConvex.fenchelBiconjugate (ImageReduction.fiberInf P.f P.A)
          (P.A.mulVec (z.x (k + 1))) = P.f (z.x (k + 1)) ∧
      IsSubgradientAt (P.reduced β).f
        ((-(P.B.mulVec (z.y k) - P.b) - β⁻¹ • z.multiplier k) -
          P.A.mulVec (z.x (k + 1)))
        (P.A.mulVec (z.x (k + 1))) := by
  have horiginal := firstBlockSubgradient P hf hβ z k
  have horiginal' : IsSubgradientAt P.f
      (P.A.transpose.mulVec
        (-(z.multiplier k + β •
          (P.A.mulVec (z.x (k + 1)) + (P.B.mulVec (z.y k) - P.b)))))
      (z.x (k + 1)) := by
    simpa only [Matrix.mulVec_neg] using horiginal
  have hfiber := ImageReduction.fiberSupportTransfer horiginal'
  have hscaled := ImageReduction.scaledFenchelBiconjugateSupport hfiber.2 hβ
  have hdef : ImageReduction.reducedFirst P.f P.A β =
      (fun q ↦ ERealConvex.fenchelBiconjugate
        (ImageReduction.fiberInf P.f P.A) q / (β : EReal)) := by
    funext q
    exact ImageReduction.reducedFirst_apply P.f P.A β q
  rw [← hdef] at hscaled
  have hnormal :
      β⁻¹ •
          (-(z.multiplier k + β •
            (P.A.mulVec (z.x (k + 1)) + (P.B.mulVec (z.y k) - P.b)))) =
        (-(P.B.mulVec (z.y k) - P.b) - β⁻¹ • z.multiplier k) -
          P.A.mulVec (z.x (k + 1)) := by
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hβ.ne']
    ring
  have hsubgradient : IsSubgradientAt (P.reduced β).f
      ((-(P.B.mulVec (z.y k) - P.b) - β⁻¹ • z.multiplier k) -
        P.A.mulVec (z.x (k + 1)))
      (P.A.mulVec (z.x (k + 1))) := by
    rw [Problem.reduced_f]
    rw [hnormal] at hscaled
    exact hscaled.2.2
  -- Touching of the fiber and biconjugate gives the two value identities.
  exact ⟨hscaled.2.1.symm, hscaled.2.1.trans hfiber.1, hsubgradient⟩

/-- A second-block update carries the touching affine-fiber values and the
reduced supporting normal in proximal center-minus-point form. -/
private lemma secondImageSupport {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hg : IsClosedProperConvex P.g) {β γ : ℝ} (hβ : 0 < β)
    (z : Trajectory P β γ) (k : ℕ) :
    ImageReduction.shiftedFiberInf P.g P.B P.b
        (P.B.mulVec (z.y (k + 1)) - P.b) =
      ERealConvex.fenchelBiconjugate
        (ImageReduction.shiftedFiberInf P.g P.B P.b)
        (P.B.mulVec (z.y (k + 1)) - P.b) ∧
      ERealConvex.fenchelBiconjugate
          (ImageReduction.shiftedFiberInf P.g P.B P.b)
          (P.B.mulVec (z.y (k + 1)) - P.b) = P.g (z.y (k + 1)) ∧
      IsSubgradientAt (P.reduced β).g
        ((-P.A.mulVec (z.x (k + 1)) - β⁻¹ • z.multiplier k) -
          (P.B.mulVec (z.y (k + 1)) - P.b))
        (P.B.mulVec (z.y (k + 1)) - P.b) := by
  have horiginal := secondBlockSubgradient P hg hβ z k
  have horiginal' : IsSubgradientAt P.g
      (P.B.transpose.mulVec
        (-(z.multiplier k + β •
          (P.B.mulVec (z.y (k + 1)) + (P.A.mulVec (z.x (k + 1)) - P.b)))))
      (z.y (k + 1)) := by
    simpa only [Matrix.mulVec_neg] using horiginal
  have hfiber := ImageReduction.shiftedFiberSupportTransfer
    (b := P.b) horiginal'
  have hscaled := ImageReduction.scaledFenchelBiconjugateSupport hfiber.2 hβ
  have hdef : ImageReduction.reducedSecond P.g P.B P.b β =
      (fun q ↦ ERealConvex.fenchelBiconjugate
        (ImageReduction.shiftedFiberInf P.g P.B P.b) q / (β : EReal)) := by
    funext q
    exact ImageReduction.reducedSecond_apply P.g P.B P.b β q
  rw [← hdef] at hscaled
  have hnormal :
      β⁻¹ •
          (-(z.multiplier k + β •
            (P.B.mulVec (z.y (k + 1)) + (P.A.mulVec (z.x (k + 1)) - P.b)))) =
        (-P.A.mulVec (z.x (k + 1)) - β⁻¹ • z.multiplier k) -
          (P.B.mulVec (z.y (k + 1)) - P.b) := by
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hβ.ne']
    ring
  have hsubgradient : IsSubgradientAt (P.reduced β).g
      ((-P.A.mulVec (z.x (k + 1)) - β⁻¹ • z.multiplier k) -
        (P.B.mulVec (z.y (k + 1)) - P.b))
      (P.B.mulVec (z.y (k + 1)) - P.b) := by
    rw [Problem.reduced_g]
    rw [hnormal] at hscaled
    exact hscaled.2.2
  -- The affine-fiber touching equations provide the second value identities.
  exact ⟨hscaled.2.1.symm, hscaled.2.1.trans hfiber.1, hsubgradient⟩

/-- Every attained first-block trajectory update has the same value under the
fiber objective, its Fenchel biconjugate, and the original objective. -/
theorem firstImage_values {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (z : Trajectory P β γ) (k : ℕ) :
    ImageReduction.fiberInf P.f P.A (P.A.mulVec (z.x (k + 1))) =
        ERealConvex.fenchelBiconjugate (ImageReduction.fiberInf P.f P.A)
          (P.A.mulVec (z.x (k + 1))) ∧
      ERealConvex.fenchelBiconjugate (ImageReduction.fiberInf P.f P.A)
          (P.A.mulVec (z.x (k + 1))) = P.f (z.x (k + 1)) := by
  have hsupport := firstImageSupport P hf hβ z k
  -- Discard the cached reduced subgradient and retain the two touching values.
  exact ⟨hsupport.1, hsupport.2.1⟩

/-- Every attained second-block trajectory update has the same value under the
affine-fiber objective, its Fenchel biconjugate, and the original objective. -/
theorem secondImage_values {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (z : Trajectory P β γ) (k : ℕ) :
    ImageReduction.shiftedFiberInf P.g P.B P.b
        (P.B.mulVec (z.y (k + 1)) - P.b) =
      ERealConvex.fenchelBiconjugate
        (ImageReduction.shiftedFiberInf P.g P.B P.b)
        (P.B.mulVec (z.y (k + 1)) - P.b) ∧
      ERealConvex.fenchelBiconjugate
          (ImageReduction.shiftedFiberInf P.g P.B P.b)
          (P.B.mulVec (z.y (k + 1)) - P.b) = P.g (z.y (k + 1)) := by
  have hsupport := secondImageSupport P hg hβ z k
  -- Discard the cached reduced subgradient and retain the affine-fiber values.
  exact ⟨hsupport.1, hsupport.2.1⟩

/-- Every attained first-block trajectory update is the first relational
proximal image update. -/
theorem firstImage_isProxPoint {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (z : Trajectory P β γ) (k : ℕ) :
    IsProxPoint (P.reduced β).f
      (-(P.B.mulVec (z.y k) - P.b) - β⁻¹ • z.multiplier k)
      (P.A.mulVec (z.x (k + 1))) := by
  have hsupport := firstImageSupport P hf hβ z k
  -- The cached normal is exactly proximal center minus the first image point.
  exact ADMM.isProxPoint_of_subgradient_center_sub hsupport.2.2

/-- Every attained second-block trajectory update is the second relational
proximal image update. -/
theorem secondImage_isProxPoint {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (z : Trajectory P β γ) (k : ℕ) :
    IsProxPoint (P.reduced β).g
      (-P.A.mulVec (z.x (k + 1)) - β⁻¹ • z.multiplier k)
      (P.B.mulVec (z.y (k + 1)) - P.b) := by
  have hsupport := secondImageSupport P hg hβ z k
  -- The cached normal is exactly proximal center minus the second image point.
  exact ADMM.isProxPoint_of_subgradient_center_sub hsupport.2.2

/-- The scaled multiplier of an exact trajectory obeys the reduced image
iteration recurrence. -/
theorem scaledMultiplier_imageUpdate {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (z : Trajectory P β γ) (k : ℕ) :
    β⁻¹ • z.multiplier (k + 1) = β⁻¹ • z.multiplier k +
      γ • (P.A.mulVec (z.x (k + 1)) +
        (P.B.mulVec (z.y (k + 1)) - P.b)) := by
  -- Scale the trajectory recurrence and cancel the positive penalty parameter.
  rw [z.multiplierStep k]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hβ.ne']
  ring

end ADMM.Trajectory

namespace ADMM

/-- For an exact trajectory with closed proper convex objectives, a KKT point,
and positive penalty and relaxation, each reduced image update has the
supporting subgradient given by its proximal center minus its new image. -/
theorem reducedTrajectorySubgradientLaws {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    ∀ k,
      IsSubgradientAt (P.reduced β).f
        (-(P.B.mulVec (z.y k) - P.b) - β⁻¹ • z.multiplier k -
          P.A.mulVec (z.x (k + 1)))
        (P.A.mulVec (z.x (k + 1))) ∧
      IsSubgradientAt (P.reduced β).g
        (-P.A.mulVec (z.x (k + 1)) - β⁻¹ • z.multiplier k -
          (P.B.mulVec (z.y (k + 1)) - P.b))
        (P.B.mulVec (z.y (k + 1)) - P.b) := by
  intro k
  exact ⟨(Trajectory.firstImageSupport P hf hβ z k).2.2,
    (Trajectory.secondImageSupport P hg hβ z k).2.2⟩

end ADMM

namespace ADMM.FiniteMemory.ReducedTrajectory

/-- An exact matrix ADMM trajectory with closed proper convex objectives,
a KKT point, and positive penalty and relaxation induces a reduced trajectory
with images `q k = A (x k)` and `v k = B (y k) - b` and scaled multiplier
`u k = β⁻¹ • multiplier k`, where `A` and `B` act by matrix-vector multiplication. -/
noncomputable def ofOriginal {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    ReducedTrajectory (P.reduced β).f (P.reduced β).g γ where
  q := fun k ↦ P.A.mulVec (z.x k)
  v := fun k ↦ P.B.mulVec (z.y k) - P.b
  u := fun k ↦ β⁻¹ • z.multiplier k
  first := fun k ↦ (ADMM.reducedTrajectorySubgradientLaws P hf hg hKKT hβ hγ z k).1
  second := fun k ↦ (ADMM.reducedTrajectorySubgradientLaws P hf hg hKKT hβ hγ z k).2
  recurrence := Trajectory.scaledMultiplier_imageUpdate P hf hg hKKT hβ hγ z

end ADMM.FiniteMemory.ReducedTrajectory
