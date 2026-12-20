/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Lagrangians of ordinary convex programs

The Lagrangian adds weighted inequality and equality constraints to the objective.
With nonnegative inequality multipliers, the weighted objective is convex on the
ambient constraint set. The extended-real Lagrangian is positive infinity outside
that set and negative infinity inside it whenever an inequality multiplier is negative.

For programs in finite real coordinates, the multiplier supremum recovers the
objective at feasible points and is positive infinity at infeasible points. The
Lagrangian minimax therefore equals the primal optimal value, and weak duality
bounds the maximin by this value.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 28.
-/

public section

open scoped BigOperators

namespace OrdinaryConvexProgram

variable {X ι κ : Type*} [AddCommGroup X] [Module ℝ X]

/-- The points in the ambient set satisfying all inequality and equality constraints. -/
@[expose] def feasibleSet (P : OrdinaryConvexProgram X ι κ) : Set X :=
  {x | x ∈ P.C ∧ (∀ i, P.g i x ≤ 0) ∧ (∀ j, P.h j x = 0)}

/-- The extended-real infimum of the objective over the feasible set. -/
@[expose] noncomputable def optimalValue (P : OrdinaryConvexProgram X ι κ) : EReal :=
  sInf ((fun x => (P.f0 x : EReal)) '' P.feasibleSet)

variable [Fintype ι] [Fintype κ]

/-- The objective plus the inequality and equality terms weighted by their respective multipliers. -/
@[expose] noncomputable def weightedObjective (P : OrdinaryConvexProgram X ι κ)
    (u : (ι → ℝ) × (κ → ℝ)) (x : X) : ℝ :=
  P.f0 x + (∑ i, u.1 i * P.g i x) + ∑ j, u.2 j * P.h j x

/-- The Lagrangian is top off the ambient set, bottom there for a negative inequality multiplier,
and the weighted objective otherwise. -/
@[expose] noncomputable def lagrangian (P : OrdinaryConvexProgram X ι κ)
    (u : (ι → ℝ) × (κ → ℝ)) (x : X) : EReal :=
  open scoped Classical in
  if x ∈ P.C then
    @ite EReal (∀ i, 0 ≤ u.1 i) (Classical.propDecidable _)
      (P.weightedObjective u x : EReal) ⊥
  else ⊤

/-- At a feasible point every Lagrangian value is bounded above by the objective. -/
theorem lagrangian_le_objective_of_feasible (P : OrdinaryConvexProgram X ι κ)
    (u : (ι → ℝ) × (κ → ℝ)) {x : X} (hx : x ∈ P.feasibleSet) :
    P.lagrangian u x ≤ (P.f0 x : EReal) := by
  classical
  rcases hx with ⟨hxC, hg, hh⟩
  by_cases hu : ∀ i, 0 ≤ u.1 i
  · rw [lagrangian, if_pos hxC, if_pos hu, EReal.coe_le_coe_iff]
    have hsum : (∑ i, u.1 i * P.g i x) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hu i) (hg i)
    simpa [weightedObjective, hh] using add_le_add_left hsum (P.f0 x)
  · simp [lagrangian, hxC, hu]

/-- At any point of the ambient set the zero multipliers recover the objective. -/
theorem lagrangian_zero (P : OrdinaryConvexProgram X ι κ) {x : X} (hx : x ∈ P.C) :
    P.lagrangian (0, 0) x = (P.f0 x : EReal) := by
  classical
  simp [lagrangian, weightedObjective, hx]

/-- The weighted objective is convex on the ambient set when the inequality weights
are nonnegative. The equality terms are affine on that set for arbitrary real weights. -/
theorem convexOn_weightedObjective (P : OrdinaryConvexProgram X ι κ)
    (u : (ι → ℝ) × (κ → ℝ)) (hu : ∀ i, 0 ≤ u.1 i) :
    ConvexOn ℝ P.C (P.weightedObjective u) := by
  -- The inequality part stays convex because each coefficient is nonnegative.
  have hineq_term :
      ∀ i : ι,
        ConvexOn ℝ P.C
          (fun x => u.1 i * P.g i x) := by
    intro i
    simpa [smul_eq_mul] using
      (ConvexOn.smul (c := u.1 i)
        (hc := hu i) (P.g_convexOn i))
  have hineq_sum :
      ConvexOn ℝ P.C
        (fun x => ∑ i : ι, u.1 i * P.g i x) := by
    classical
    have hs :
        ∀ s : Finset (ι),
          ConvexOn ℝ P.C
            (fun x => Finset.sum s (fun i => u.1 i * P.g i x)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using (convexOn_const (s := P.C) (c := (0 : ℝ)) P.C_convex)
      | @insert i s hi hs =>
          simpa only [Finset.sum_insert hi, Pi.add_apply, Pi.add_def] using ConvexOn.add (hineq_term i) hs
    simpa using hs Finset.univ
  -- The equality part stays affine, hence convex, even without a sign restriction.
  have hequality_term :
      ∀ i : κ,
        ConvexOn ℝ P.C
          (fun x => u.2 i * P.h i x) := by
    intro i
    rcases P.h_affineOn i with ⟨a, ha⟩
    have hscaled_affine_raw :
        ConvexOn ℝ P.C ((u.2 i) • a) := by
      refine ⟨P.C_convex, ?_⟩
      intro x hx y hy α β hα hβ hαβ
      exact
        le_of_eq
          (Convex.combo_affine_apply
            (x := x) (y := y) (a := α) (b := β)
            (f := (u.2 i) • a) hαβ)
    have hscaled_affine :
        ConvexOn ℝ P.C (fun x => u.2 i * a x) := by
      exact hscaled_affine_raw
    refine hscaled_affine.congr ?_
    intro x hx
    simp [ha hx]
  have hequality_sum :
      ConvexOn ℝ P.C
        (fun x => ∑ i : κ, u.2 i * P.h i x) := by
    classical
    have hs :
        ∀ s : Finset (κ),
          ConvexOn ℝ P.C
            (fun x => Finset.sum s (fun i => u.2 i * P.h i x)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using (convexOn_const (s := P.C) (c := (0 : ℝ)) P.C_convex)
      | @insert i s hi hs =>
          simpa only [Finset.sum_insert hi, Pi.add_apply, Pi.add_def] using ConvexOn.add (hequality_term i) hs
    simpa using hs Finset.univ
  exact (P.f0_convexOn.add hineq_sum).add hequality_sum

end OrdinaryConvexProgram

namespace BookOrdinaryConvexProgram

variable {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)

/-- The first `r` components of a multiplier vector, corresponding to the inequality constraints. -/
@[expose] def inequalityMultipliers {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) : Fin r → ℝ :=
  lambda ∘ Fin.castLE P.inequalityCount_le_constraintCount

/-- The remaining `m - r` components of a multiplier vector, corresponding to the equality
constraints. -/
@[expose] def equalityMultipliers {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) : Fin (m - r) → ℝ :=
  lambda ∘ Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) ∘ Fin.natAdd r

/-- Split the multiplier vector into its first `r` inequality and last `m - r` equality
coordinates. -/
@[expose] def splitMultipliers (u : Fin m → ℝ) : (Fin r → ℝ) × (Fin (m - r) → ℝ) :=
  (P.inequalityMultipliers u, P.equalityMultipliers u)

/-- Every pair of inequality and equality multiplier families comes from a coordinate vector. -/
theorem splitMultipliers_surjective : Function.Surjective P.splitMultipliers := by
  rintro ⟨a, b⟩
  have h : r + (m - r) = m := Nat.add_sub_of_le P.inequalityCount_le_constraintCount
  refine ⟨Fin.append a b ∘ Fin.cast h.symm, Prod.ext ?_ ?_⟩
  · funext i
    have hi : Fin.cast h.symm (Fin.castLE P.inequalityCount_le_constraintCount i) =
        Fin.castAdd (m - r) i := Fin.ext rfl
    change Fin.append a b (Fin.cast h.symm (Fin.castLE P.inequalityCount_le_constraintCount i)) = a i
    rw [hi, Fin.append_left]
  · funext j
    change Fin.append a b (Fin.cast h.symm (Fin.cast h (Fin.natAdd r j))) = b j
    have hj : Fin.cast h.symm (Fin.cast h (Fin.natAdd r j)) = Fin.natAdd r j := Fin.ext rfl
    rw [hj, Fin.append_right]

/-- Evaluate the Lagrangian after splitting the coordinate multiplier into its two blocks. -/
@[expose] noncomputable def lagrangianAtCoordinates (u : Fin m → ℝ) (x : Fin n → ℝ) : EReal :=
  P.asOrdinaryConvexProgram.lagrangian (P.splitMultipliers u) x

/-- The infimum of the Lagrangian over the primal variable for a fixed multiplier vector. -/
@[expose] noncomputable def lagrangianPrimalInf (u : Fin m → ℝ) : EReal :=
  sInf (Set.range fun x => P.lagrangianAtCoordinates u x)

/-- The maximized primal infimum `sup_u inf_x L(u, x)` of the Lagrangian. -/
@[expose] noncomputable def lagrangianMaximin : EReal :=
  sSup (Set.range fun u => P.lagrangianPrimalInf u)

/-- The minimized dual supremum `inf_x sup_u L(u, x)` of the Lagrangian. -/
@[expose] noncomputable def lagrangianMinimax : EReal :=
  sInf (Set.range fun x => sSup (Set.range fun u => P.lagrangianAtCoordinates u x))

/-- Every Lagrangian value dominates the primal infimum for the same multiplier. -/
theorem lagrangianPrimalInf_le_lagrangian (u : Fin m → ℝ) (x : Fin n → ℝ) :
    P.lagrangianPrimalInf u ≤ P.lagrangianAtCoordinates u x :=
  sInf_le ⟨x, rfl⟩

/-- Weak duality bounds every fixed-multiplier primal infimum by the optimal value. -/
theorem lagrangianPrimalInf_le_optimalValue (u : Fin m → ℝ) :
    P.lagrangianPrimalInf u ≤ P.asOrdinaryConvexProgram.optimalValue := by
  apply le_sInf
  rintro _ ⟨x, hx, rfl⟩
  exact (P.lagrangianPrimalInf_le_lagrangian u x).trans
    (P.asOrdinaryConvexProgram.lagrangian_le_objective_of_feasible (P.splitMultipliers u) hx)

/-- At a feasible point the supremum over all multipliers is the objective value. -/
theorem lagrangianDualSup_eq_objective_of_feasible {x : Fin n → ℝ}
    (hx : x ∈ P.asOrdinaryConvexProgram.feasibleSet) :
    sSup (Set.range fun u => P.lagrangianAtCoordinates u x) = (P.objective x : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨u, rfl⟩
    exact P.asOrdinaryConvexProgram.lagrangian_le_objective_of_feasible (P.splitMultipliers u) hx
  · obtain ⟨u, hu⟩ := P.splitMultipliers_surjective (0, 0)
    apply le_sSup
    refine ⟨u, ?_⟩
    change P.asOrdinaryConvexProgram.lagrangian (P.splitMultipliers u) x = _
    rw [hu]
    exact P.asOrdinaryConvexProgram.lagrangian_zero hx.1

private theorem weightedObjective_ge_of_not_feasible {x : Fin n → ℝ}
    (hx : x ∈ P.constraintSet) (hf : x ∉ P.asOrdinaryConvexProgram.feasibleSet) (M : ℝ) :
    ∃ u : (Fin r → ℝ) × (Fin (m - r) → ℝ),
      (∀ i, 0 ≤ u.1 i) ∧ M ≤ P.asOrdinaryConvexProgram.weightedObjective u x := by
  classical
  by_cases hg : ∀ i, P.inequalityConstraint i x ≤ 0
  · have hh : ¬ ∀ j, P.equalityConstraint j x = 0 := fun h => hf ⟨hx, hg, h⟩
    simp only [not_forall] at hh
    obtain ⟨j, hj⟩ := hh
    let t := (M - P.objective x) / P.equalityConstraint j x
    let b : Fin (m - r) → ℝ := fun k => if j = k then t else 0
    have hsum : (∑ k, b k * P.equalityConstraint k x) = t * P.equalityConstraint j x := by
      rw [Finset.sum_eq_single j]
      · simp [b]
      · intro k _ hk
        simp [b, Ne.symm hk]
      · simp
    refine ⟨(0, b), by simp, ?_⟩
    change M ≤ P.objective x + (∑ i : Fin r, (0 : ℝ) * P.inequalityConstraint i x) +
      ∑ k, b k * P.equalityConstraint k x
    rw [hsum]
    simp [t, div_mul_cancel₀ _ hj]
  · simp only [not_forall, not_le] at hg
    obtain ⟨i, hi⟩ := hg
    let t := max 0 (M - P.objective x) / P.inequalityConstraint i x
    let a : Fin r → ℝ := fun k => if i = k then t else 0
    have hsum : (∑ k, a k * P.inequalityConstraint k x) = t * P.inequalityConstraint i x := by
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro k _ hk
        simp [a, Ne.symm hk]
      · simp
    have ht : 0 ≤ t := div_nonneg (le_max_left _ _) hi.le
    refine ⟨(a, 0), fun k => by dsimp [a]; split <;> simp_all, ?_⟩
    change M ≤ P.objective x + (∑ k, a k * P.inequalityConstraint k x) +
      ∑ j : Fin (m - r), (0 : ℝ) * P.equalityConstraint j x
    rw [hsum]
    simp only [t, div_mul_cancel₀ _ hi.ne', zero_mul, Finset.sum_const_zero, add_zero]
    linarith [le_max_right 0 (M - P.objective x)]

/-- At an infeasible point the supremum of the Lagrangian over all multipliers is top. -/
theorem lagrangianDualSup_eq_top_of_not_feasible {x : Fin n → ℝ}
    (hx : x ∉ P.asOrdinaryConvexProgram.feasibleSet) :
    sSup (Set.range fun u => P.lagrangianAtCoordinates u x) = ⊤ := by
  classical
  by_cases hxC : x ∈ P.constraintSet
  · apply (EReal.eq_top_iff_forall_lt _).2
    intro M
    obtain ⟨v, hv, hM⟩ := P.weightedObjective_ge_of_not_feasible hxC hx (M + 1)
    obtain ⟨u, hu⟩ := P.splitMultipliers_surjective v
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one M)) (le_trans ?_ (le_sSup ⟨u, rfl⟩))
    have hxC' : x ∈ P.asOrdinaryConvexProgram.C := hxC
    simpa only [lagrangianAtCoordinates, hu, OrdinaryConvexProgram.lagrangian,
      if_pos hxC', if_pos hv, EReal.coe_le_coe_iff] using! hM
  · apply top_unique
    exact le_sSup ⟨0, by
      have hxC' : x ∉ P.asOrdinaryConvexProgram.C := hxC
      simp [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, hxC']⟩


/-- The infimum over primal points of the multiplier supremum equals the primal optimal value. -/
theorem lagrangianMinimax_eq_optimalValue :
    P.lagrangianMinimax = P.asOrdinaryConvexProgram.optimalValue := by
  apply le_antisymm
  · -- On feasible points the multiplier supremum is the objective.
    apply le_sInf
    rintro _ ⟨x, hx, rfl⟩
    change P.lagrangianMinimax ≤ (P.objective x : EReal)
    rw [← P.lagrangianDualSup_eq_objective_of_feasible hx]
    exact sInf_le ⟨x, rfl⟩
  · -- Infeasible points contribute only top to the minimax infimum.
    apply le_sInf
    rintro _ ⟨x, rfl⟩
    change _ ≤ sSup (Set.range fun u => P.lagrangianAtCoordinates u x)
    by_cases hx : x ∈ P.asOrdinaryConvexProgram.feasibleSet
    · rw [P.lagrangianDualSup_eq_objective_of_feasible hx]
      exact sInf_le ⟨x, hx, rfl⟩
    · rw [P.lagrangianDualSup_eq_top_of_not_feasible hx]
      exact le_top

/-- The Lagrangian maximin is bounded above by the Lagrangian minimax. -/
theorem lagrangianMaximin_le_lagrangianMinimax :
    P.lagrangianMaximin ≤ P.lagrangianMinimax :=
  iSup_iInf_le_iInf_iSup P.lagrangianAtCoordinates

/-- With an empty ambient constraint set the Lagrangian is constantly top, so the primal
infimum is top for every multiplier. -/
theorem lagrangianPrimalInf_eq_top_of_constraintSet_eq_empty (u : Fin m → ℝ)
    (hC : P.constraintSet = ∅) :
    P.lagrangianPrimalInf u = ⊤ := by
  classical
  have h : P.asOrdinaryConvexProgram.C = ∅ := hC
  simp [lagrangianPrimalInf, lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, h]

/-- With an empty ambient constraint set every fixed-multiplier primal infimum is top, so
the maximin is top. -/
theorem lagrangianMaximin_eq_top_of_constraintSet_eq_empty (hC : P.constraintSet = ∅) :
    P.lagrangianMaximin = ⊤ := by
  simp [lagrangianMaximin, P.lagrangianPrimalInf_eq_top_of_constraintSet_eq_empty _ hC]

/-- With an empty ambient constraint set there are no feasible points, so the minimax is top. -/
theorem lagrangianMinimax_eq_top_of_constraintSet_eq_empty (hC : P.constraintSet = ∅) :
    P.lagrangianMinimax = ⊤ := by
  have h : P.asOrdinaryConvexProgram.C = ∅ := hC
  rw [P.lagrangianMinimax_eq_optimalValue]
  simp [OrdinaryConvexProgram.optimalValue, OrdinaryConvexProgram.feasibleSet, h]

/-- With an empty ambient constraint set the fixed-multiplier primal infimum, maximin and
minimax are all top, so their common value is strictly above bottom. -/
theorem minimax_chain_of_constraintSet_eq_empty (u : Fin m → ℝ)
    (hC : P.constraintSet = ∅) :
    (⊥ : EReal) < P.lagrangianPrimalInf u ∧
      P.lagrangianPrimalInf u = P.lagrangianMaximin ∧
      P.lagrangianMaximin = P.lagrangianMinimax := by
  rw [P.lagrangianPrimalInf_eq_top_of_constraintSet_eq_empty u hC,
    P.lagrangianMaximin_eq_top_of_constraintSet_eq_empty hC,
    P.lagrangianMinimax_eq_top_of_constraintSet_eq_empty hC]
  exact ⟨bot_lt_top, rfl, rfl⟩

/-- On a nonempty ambient constraint set a primal infimum strictly above bottom forces
all inequality multipliers to be nonnegative. -/
theorem multiplier_nonneg_of_bot_lt_lagrangianPrimalInf
    (hC : P.constraintSet.Nonempty) {u : Fin m → ℝ}
    (hbot : (⊥ : EReal) < P.lagrangianPrimalInf u) :
    ∀ i, 0 ≤ (P.splitMultipliers u).1 i := by
  classical
  by_contra hu
  obtain ⟨x, hx⟩ := hC
  have hxC : x ∈ P.asOrdinaryConvexProgram.C := hx
  -- An inadmissible multiplier gives bottom at every point of the ambient set.
  have hL : P.lagrangianAtCoordinates u x = ⊥ := by
    simp [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, hxC, hu]
  exact (not_le_of_gt hbot) ((P.lagrangianPrimalInf_le_lagrangian u x).trans_eq hL)

/-- For nonnegative inequality multipliers, the infimum of the weighted objective over
the ambient constraint set equals the fixed-multiplier infimum of the Lagrangian. -/
theorem kuhnTuckerInf_eq_lagrangianPrimalInf {u : Fin m → ℝ}
    (hu : ∀ i, 0 ≤ (P.splitMultipliers u).1 i) :
    sInf ((fun x => (P.asOrdinaryConvexProgram.weightedObjective (P.splitMultipliers u) x :
      EReal)) '' P.constraintSet) = P.lagrangianPrimalInf u := by
  classical
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ P.asOrdinaryConvexProgram.C
    · simpa only [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, if_pos hx,
        if_pos hu] using
        (sInf_le ⟨x, hx, rfl⟩ :
          sInf ((fun y => (P.asOrdinaryConvexProgram.weightedObjective
            (P.splitMultipliers u) y : EReal)) '' P.constraintSet) ≤
            (P.asOrdinaryConvexProgram.weightedObjective (P.splitMultipliers u) x : EReal))
    · simp [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, hx]
  · apply le_sInf
    rintro _ ⟨x, hx, rfl⟩
    have hxC : x ∈ P.asOrdinaryConvexProgram.C := hx
    simpa only [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, if_pos hxC,
      if_pos hu] using P.lagrangianPrimalInf_le_lagrangian u x

/-- The feasible set is the intersection of the ambient set with the nonpositive sublevels
of the inequality constraints and the zero sets of the equality constraints. -/
@[expose] def feasibleSet {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) :
    Set (Fin n → ℝ) :=
  {x | x ∈ P.constraintSet ∧
    (∀ i : Fin r, P.inequalityConstraint i x ≤ 0) ∧
    (∀ i : Fin (m - r), P.equalityConstraint i x = 0)}

/-- The weighted objective `f₀ + λ₁ f₁ + ⋯ + λ_m f_m` attached to a multiplier vector. -/
@[expose] def kuhnTuckerObjective {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x =>
    P.objective x +
      (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
      ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x

/-- Nonnegative inequality multipliers preserve convexity of the weighted Kuhn–Tucker
objective on the ambient constraint set. The equality multipliers can have either sign. -/
theorem convexOn_kuhnTuckerObjective
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) :
    ConvexOn ℝ P.constraintSet (P.kuhnTuckerObjective lambda) := by
  exact P.asOrdinaryConvexProgram.convexOn_weightedObjective (P.splitMultipliers lambda)
    hlambda_nonneg

/-- The extended-real Kuhn–Tucker objective agrees with the real weighted objective
on the ambient set and takes value `+∞` elsewhere. Its global infimum therefore minimizes
the weighted objective over the ambient set. -/
@[expose] noncomputable def extendedKuhnTuckerObjective {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) : (Fin n → ℝ) → EReal :=
  fun x =>
    open scoped Classical in
    if x ∈ P.constraintSet then
      (P.kuhnTuckerObjective lambda x : EReal)
    else
      (⊤ : EReal)

/-- The optimal value of an ordinary convex program, expressed as an infimum in `EReal`. -/
@[expose] noncomputable def optimalValue {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) :
    EReal :=
  sInf ((fun x => ((P.objective x : ℝ) : EReal)) '' P.feasibleSet)

/-- On the ambient set, the indicator-extended Kuhn–Tucker objective agrees with
the real-valued weighted objective. -/
theorem extendedKuhnTuckerObjective_of_mem
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ P.constraintSet) :
    P.extendedKuhnTuckerObjective lambda x = ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) := by
  -- On `constraintSet`, the defining `if` of the extended objective selects the finite branch.
  simp [BookOrdinaryConvexProgram.extendedKuhnTuckerObjective, hx]

/-- The extended Kuhn–Tucker objective is positive infinity outside the ambient set. -/
theorem extendedKuhnTuckerObjective_of_not_mem
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : x ∉ P.constraintSet) :
    P.extendedKuhnTuckerObjective lambda x = ⊤ := by
  simp [extendedKuhnTuckerObjective, hx]

/-- At a feasible point the Kuhn–Tucker objective is at most the original objective
when every inequality multiplier is nonnegative. -/
theorem kuhnTuckerObjective_le_of_feasible
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ P.feasibleSet)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) :
    P.kuhnTuckerObjective lambda x ≤ P.objective x := by
  rcases hx with ⟨_, hxIneq, hxEq⟩
  -- Each weighted inequality term is nonpositive at a feasible point.
  have hineq_sum_nonpos :
      ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hlambda_nonneg i) (hxIneq i)
  -- Each equality term vanishes because feasibility imposes exact equality.
  have heq_sum_zero :
      ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    simp [hxEq i]
  -- After expanding `h`, only a nonpositive correction to `f₀` remains.
  unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
  linarith

/-- The multiplier vectors for `P` whose inequality components are nonnegative. -/
@[expose] def lagrangeMultiplierSet {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) : Set (Fin m → ℝ) :=
  {lambda | ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i}

/-- For an admissible multiplier, the coordinate Lagrangian equals the
indicator-extended weighted objective. -/
theorem lagrangianAtCoordinates_eq_extendedObjective
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ)
    (hu : u ∈ P.lagrangeMultiplierSet) (x : Fin n → ℝ) :
    P.lagrangianAtCoordinates u x = P.extendedKuhnTuckerObjective u x := by
  by_cases hx : x ∈ P.constraintSet
  · have hu' : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers u i := hu
    simp [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian,
      extendedKuhnTuckerObjective, asOrdinaryConvexProgram, splitMultipliers,
      hx, hu', OrdinaryConvexProgram.weightedObjective, kuhnTuckerObjective]
  · simp [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian,
      extendedKuhnTuckerObjective, asOrdinaryConvexProgram, hx]

/-- Replacing an inequality multiplier changes the weighted objective by the
multiplier increment times the corresponding constraint. -/
theorem kuhnTuckerObjective_update_inequality
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (i0 : Fin r) (b : ℝ) (x : Fin n → ℝ) :
    P.kuhnTuckerObjective
        (Function.update lambda (Fin.castLE P.inequalityCount_le_constraintCount i0) b) x =
      P.kuhnTuckerObjective lambda x +
        (b - P.inequalityMultipliers lambda i0) * P.inequalityConstraint i0 x := by
  classical
  -- Expand the definition and treat the two finite sums separately.
  unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
  let k0 : Fin m := Fin.castLE P.inequalityCount_le_constraintCount i0
  -- The equality-multiplier sum is unchanged because the update index lies strictly below `r`.
  have heq_sum :
      (∑ j : Fin (m - r),
            P.equalityMultipliers (Function.update lambda k0 b) j *
              P.equalityConstraint j x) =
        ∑ j : Fin (m - r), P.equalityMultipliers lambda j * P.equalityConstraint j x := by
    -- Rewrite as a `Finset.univ.sum` and compare summands.
    change
      (Finset.univ.sum fun j : Fin (m - r) =>
          P.equalityMultipliers (Function.update lambda k0 b) j * P.equalityConstraint j x) =
        Finset.univ.sum fun j : Fin (m - r) =>
          P.equalityMultipliers lambda j * P.equalityConstraint j x
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hne :
        Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) (Fin.natAdd r j) ≠ k0 := by
      -- Compare `val`: the left-hand side is at least `r`, while `k0.val < r`.
      intro hEq
      have hval := congr_arg Fin.val hEq
      have hr_le :
          r ≤
            (Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) (Fin.natAdd r j) :
                Fin m).val := by
        simp
      have hk_lt : (k0 : Fin m).val < r := by
        -- `k0` is the `castLE` of an element of `Fin r`.
        simpa [k0] using i0.isLt
      exact (Nat.not_lt_of_ge hr_le) (hval ▸ hk_lt)
    simp [BookOrdinaryConvexProgram.equalityMultipliers, k0, Function.update, hne]
  -- The inequality-multiplier sum changes only at index `i0`.
  let g : Fin r → ℝ := fun i => P.inequalityMultipliers lambda i * P.inequalityConstraint i x
  have hsum_ineq :
      (∑ i : Fin r,
            P.inequalityMultipliers (Function.update lambda k0 b) i *
              P.inequalityConstraint i x) =
        (∑ i : Fin r, g i) + (b - P.inequalityMultipliers lambda i0) * P.inequalityConstraint i0 x := by
    -- Identify the updated summand function as `Function.update g i0 (b * f_i0(x))`.
    have hfun :
        (fun i : Fin r =>
              P.inequalityMultipliers (Function.update lambda k0 b) i * P.inequalityConstraint i x) =
          Function.update g i0 (b * P.inequalityConstraint i0 x) := by
      funext i
      by_cases hi : i = i0
      · subst hi
        simp [g, BookOrdinaryConvexProgram.inequalityMultipliers, k0]
      · have hcastne : Fin.castLE P.inequalityCount_le_constraintCount i ≠ k0 := by
          intro hEq
          have : i = i0 := by
            -- `castLE` is injective, and `k0 = castLE i0` by definition.
            have hEq' : Fin.castLE P.inequalityCount_le_constraintCount i =
                Fin.castLE P.inequalityCount_le_constraintCount i0 := by
              simpa [k0] using hEq
            exact (Fin.castLE_injective P.inequalityCount_le_constraintCount) hEq'
          exact hi this
        simp [g, BookOrdinaryConvexProgram.inequalityMultipliers, k0, Function.update, hi, hcastne]
    -- Rewrite both sides in `Finset` form and apply `sum_update_of_mem`.
    have hmem : i0 ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i0
    have hsdiff :
        (Finset.univ \ {i0} : Finset (Fin r)) = (Finset.univ.erase i0) := by
      simpa using (Finset.sdiff_singleton_eq_erase i0 (Finset.univ : Finset (Fin r)))
    have hsum_update :
        (Finset.univ.sum (Function.update g i0 (b * P.inequalityConstraint i0 x))) =
          b * P.inequalityConstraint i0 x + Finset.sum (Finset.univ.erase i0) g := by
      -- The library lemma uses `univ \ {i0}`; rewrite it as `erase`.
      have :=
        (Finset.sum_update_of_mem hmem (f := g) (b := b * P.inequalityConstraint i0 x))
      -- Turn `\ {i0}` into `erase i0`.
      simpa [hsdiff] using this
    have hsum_split :
        (Finset.univ.sum g) = g i0 + Finset.sum (Finset.univ.erase i0) g := by
      rw [add_comm]
      exact
        (Finset.sum_erase_add (s := Finset.univ) (a := i0) (f := g) (Finset.mem_univ i0)).symm
    -- Combine the update formula with the split sum and simplify the algebra.
    have :
        (Finset.univ.sum
            (fun i : Fin r =>
              P.inequalityMultipliers (Function.update lambda k0 b) i *
                P.inequalityConstraint i x)) =
          (Finset.univ.sum g) + (b - P.inequalityMultipliers lambda i0) * P.inequalityConstraint i0 x := by
      -- Rewrite the left-hand side by `hfun`, then compare `sum_update` with `sum_split`.
      have hL :
          (Finset.univ.sum fun i : Fin r =>
              P.inequalityMultipliers (Function.update lambda k0 b) i * P.inequalityConstraint i x) =
            Finset.univ.sum (Function.update g i0 (b * P.inequalityConstraint i0 x)) := by
        simpa [hfun]
      -- Use the explicit update and split formulas; only one summand changes.
      rw [hL, hsum_update, hsum_split]
      simp [g]
      ring
    -- Return from `Finset` form to the original `∑` notation.
    simpa using this
  -- Reassemble the full expression.
  rw [hsum_ineq, heq_sum]
  ring

/-- Replacing an equality multiplier changes the weighted objective by the
multiplier increment times the corresponding constraint. -/
theorem kuhnTuckerObjective_update_equality
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (j0 : Fin (m - r)) (b : ℝ) (x : Fin n → ℝ) :
    P.kuhnTuckerObjective
        (Function.update lambda
          (Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) (Fin.natAdd r j0)) b) x =
      P.kuhnTuckerObjective lambda x +
        (b - P.equalityMultipliers lambda j0) * P.equalityConstraint j0 x := by
  classical
  -- Expand the definition and treat the two finite sums separately.
  unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
  let k0 : Fin m :=
    Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) (Fin.natAdd r j0)
  -- The inequality-multiplier sum is unchanged because the update index lies in the equality block.
  have hineq_sum :
      (∑ i : Fin r,
            P.inequalityMultipliers (Function.update lambda k0 b) i *
              P.inequalityConstraint i x) =
        ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x := by
    change
      (Finset.univ.sum fun i : Fin r =>
          P.inequalityMultipliers (Function.update lambda k0 b) i * P.inequalityConstraint i x) =
        Finset.univ.sum fun i : Fin r =>
          P.inequalityMultipliers lambda i * P.inequalityConstraint i x
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hne : Fin.castLE P.inequalityCount_le_constraintCount i ≠ k0 := by
      intro hEq
      have hval := congr_arg Fin.val hEq
      have hi_lt :
          (Fin.castLE P.inequalityCount_le_constraintCount i : Fin m).val < r := by
        simpa using i.isLt
      have hr_le : r ≤ (k0 : Fin m).val := by
        simp [k0]
      exact (Nat.not_lt_of_ge hr_le) (hval ▸ hi_lt)
    simp [BookOrdinaryConvexProgram.inequalityMultipliers, k0, Function.update, hne]
  -- The equality-multiplier sum changes only at index `j0`.
  let g : Fin (m - r) → ℝ := fun j => P.equalityMultipliers lambda j * P.equalityConstraint j x
  have hsum_eq :
      (∑ j : Fin (m - r),
            P.equalityMultipliers (Function.update lambda k0 b) j *
              P.equalityConstraint j x) =
        (∑ j : Fin (m - r), g j) + (b - P.equalityMultipliers lambda j0) * P.equalityConstraint j0 x := by
    have hfun :
        (fun j : Fin (m - r) =>
              P.equalityMultipliers (Function.update lambda k0 b) j * P.equalityConstraint j x) =
          Function.update g j0 (b * P.equalityConstraint j0 x) := by
      funext j
      by_cases hj : j = j0
      · subst hj
        simp [g, BookOrdinaryConvexProgram.equalityMultipliers, k0]
      · have hne :
            Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) (Fin.natAdd r j) ≠ k0 := by
          intro hEq
          have hcastinj : Fin.natAdd r j = Fin.natAdd r j0 := by
            -- The cast is injective; move the equality back before the cast.
            apply (Fin.cast_injective (Nat.add_sub_of_le P.inequalityCount_le_constraintCount))
            simpa [k0] using hEq
          exact hj ((Fin.natAdd_inj r).1 hcastinj)
        simp [g, BookOrdinaryConvexProgram.equalityMultipliers, k0, Function.update, hj, hne]
    have hmem : j0 ∈ (Finset.univ : Finset (Fin (m - r))) := Finset.mem_univ j0
    have hsdiff :
        (Finset.univ \ {j0} : Finset (Fin (m - r))) = (Finset.univ.erase j0) := by
      simpa using (Finset.sdiff_singleton_eq_erase j0 (Finset.univ : Finset (Fin (m - r))))
    have hsum_update :
        (Finset.univ.sum (Function.update g j0 (b * P.equalityConstraint j0 x))) =
          b * P.equalityConstraint j0 x + Finset.sum (Finset.univ.erase j0) g := by
      have :=
        (Finset.sum_update_of_mem hmem (f := g) (b := b * P.equalityConstraint j0 x))
      simpa [hsdiff] using this
    have hsum_split :
        (Finset.univ.sum g) = g j0 + Finset.sum (Finset.univ.erase j0) g := by
      rw [add_comm]
      exact
        (Finset.sum_erase_add (s := Finset.univ) (a := j0) (f := g) (Finset.mem_univ j0)).symm
    have :
        (Finset.univ.sum
            (fun j : Fin (m - r) =>
              P.equalityMultipliers (Function.update lambda k0 b) j * P.equalityConstraint j x)) =
          (Finset.univ.sum g) + (b - P.equalityMultipliers lambda j0) * P.equalityConstraint j0 x := by
      have hL :
          (Finset.univ.sum fun j : Fin (m - r) =>
              P.equalityMultipliers (Function.update lambda k0 b) j * P.equalityConstraint j x) =
            Finset.univ.sum (Function.update g j0 (b * P.equalityConstraint j0 x)) := by
        simpa [hfun]
      rw [hL, hsum_update, hsum_split]
      simp [g]
      ring
    simpa using this
  -- Reassemble the full expression.
  rw [hineq_sum, hsum_eq]
  ring

end BookOrdinaryConvexProgram
