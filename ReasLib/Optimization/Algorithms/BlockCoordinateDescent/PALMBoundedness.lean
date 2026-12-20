/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALMDescent
import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Optimization.Algorithms.Descent.SufficientDecrease

/-!
# Boundedness of PALM iterates

Once the first sweep has finite objective value, descent keeps the tail in
a fixed real sublevel set. This bounds the run when the full objective has
bounded real sublevel sets.

Alternatively, lower bounds on the two block terms and on the coupling along
the run place the tail in a product of block sublevel sets. If these sets are
bounded, adjoining the initial point gives a bounded run even when its
initial objective value is infinite.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace PALM

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hModuliX : NNReal.HasPositiveIntervalBounds (fun k ↦ L₁ (z k).2))
  (hModuliY : NNReal.HasPositiveIntervalBounds (fun k ↦ L₂ (z k).1))
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun point : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      H point.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z)

/-- Subtracting a real lower bound for one summand from a
real upper bound for the sum gives an upper bound for the other summand. -/
private lemma le_coe_sub_of_add_le {u v : WithTop ℝ} {lower cap : ℝ}
    (hLower : (lower : WithTop ℝ) ≤ v) (hCap : u + v ≤ (cap : WithTop ℝ)) :
    u ≤ ((cap - lower : ℝ) : WithTop ℝ) := by
  -- Replace `v` by its lower bound, then cancel that finite summand.
  have hShift : u + (lower : WithTop ℝ) ≤
      ((cap - lower : ℝ) : WithTop ℝ) + (lower : WithTop ℝ) := by
    rw [← WithTop.coe_add, sub_add_cancel]
    exact (add_le_add le_rfl hLower).trans hCap
  exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top hShift

/-- An upper bound on the objective and lower bounds on its
terms put the two coordinates in corresponding block sublevel sets. -/
private lemma mem_block_sublevels_of_objective_le
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} {cap lowerF lowerG lowerH : ℝ}
    (hCap : objective f g H p ≤ (cap : WithTop ℝ))
    (hF : (lowerF : WithTop ℝ) ≤ f p.1) (hG : (lowerG : WithTop ℝ) ≤ g p.2)
    (hCoupling : lowerH ≤ H p) :
    p ∈ {x | f x ≤ ((cap - (lowerG + lowerH) : ℝ) : WithTop ℝ)} ×ˢ
      {y | g y ≤ ((cap - (lowerF + lowerH) : ℝ) : WithTop ℝ)} := by
  -- For each coordinate, group the other block cost with the coupling and subtract their bound.
  rcases p with ⟨x, y⟩
  rw [objective_apply f g H x y] at hCap
  have hCoupling' : (lowerH : WithTop ℝ) ≤ (H (x, y) : WithTop ℝ) :=
    WithTop.coe_le_coe.mpr hCoupling
  have hOtherForF : ((lowerG + lowerH : ℝ) : WithTop ℝ) ≤ g y + (H (x, y) : WithTop ℝ) := by
    rw [WithTop.coe_add]
    exact add_le_add hG hCoupling'
  have hOtherForG : ((lowerF + lowerH : ℝ) : WithTop ℝ) ≤ f x + (H (x, y) : WithTop ℝ) := by
    rw [WithTop.coe_add]
    exact add_le_add hF hCoupling'
  refine Set.mem_prod.mpr
    ⟨le_coe_sub_of_add_le hOtherForF ?_, le_coe_sub_of_add_le hOtherForG ?_⟩
  · rwa [← add_assoc]
  · rwa [← add_assoc, add_comm (g y) (f x)]

include hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hModuliX hModuliY hJoint hγ₁ hγ₂ hRun

/-- If both block terms have bounded real sublevel sets and the
coupling `H` is bounded below along the PALM run `z`, then the run is bounded. -/
theorem isBounded_range_of_block_sublevels
    (hfLevelSets : ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ WithTop.some a})
    (hgLevelSets : ∀ a : ℝ, Bornology.IsBounded {y | g y ≤ WithTop.some a})
    (hCouplingBelow : BddBelow (Set.range (H ∘ z))) :
    Bornology.IsBounded (Set.range z) := by
  -- The objective at `z 1` is finite and caps the energy of every successor.
  obtain ⟨cap, hCap⟩ := WithTop.ne_top_iff_exists.mp
    (PALM.objective_lt_top_succ hfProper hgProper hRun 0).ne
  obtain ⟨_, _, hLowerX, hX⟩ := hModuliX
  obtain ⟨_, _, hLowerY, hY⟩ := hModuliY
  have hAnti := PALM.objectiveAntitone hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
    hfBelow hgBelow hSliceX hSliceY hLowerX hLowerY hX hY hJoint hγ₁ hγ₂ hRun
  -- The lower bounds turn that common cap into a fixed bounded product for the tail.
  obtain ⟨lowerF, hF⟩ := hfProper.exists_real_lower_bound hfBelow
  obtain ⟨lowerG, hG⟩ := hgProper.exists_real_lower_bound hgBelow
  obtain ⟨lowerH, hCoupling⟩ := hCouplingBelow
  have hProduct := (hfLevelSets (cap - (lowerG + lowerH))).prod
    (hgLevelSets (cap - (lowerF + lowerH)))
  -- Adjoin the initial point without requiring its objective value to be finite.
  rw [← Nat.range_of_succ z]
  refine Bornology.isBounded_singleton.union (hProduct.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact mem_block_sublevels_of_objective_le
    ((hAnti (Nat.succ_le_succ (Nat.zero_le k))).trans_eq hCap.symm)
    (hF _) (hG _) (hCoupling ⟨k + 1, rfl⟩)

/-- A PALM run is also bounded when the full objective has bounded
real sublevel sets. The initial objective value may be infinite. -/
theorem isBounded_range_of_objective_sublevels
    (hObjectiveLevelSets : ∀ a : ℝ,
      Bornology.IsBounded {point | objective f g H point ≤ WithTop.some a}) :
    Bornology.IsBounded (Set.range z) := by
  obtain ⟨_, _, hLowerX, hX⟩ := hModuliX
  obtain ⟨_, _, hLowerY, hY⟩ := hModuliY
  have hAnti := PALM.objectiveAntitone hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
    hfBelow hgBelow hSliceX hSliceY hLowerX hLowerY hX hY hJoint hγ₁ hγ₂ hRun
  refine Function.isBounded_range_of_bounded_sublevels_of_descent
    (objective f g H) z (fun _ ↦ 0) hObjectiveLevelSets
    (objective_lt_top_succ hfProper hgProper hRun 0) (fun _ ↦ le_rfl) ?_
  intro k
  simpa only [WithTop.coe_zero, add_zero] using hAnti (Nat.le_succ k)

end PALM
