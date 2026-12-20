/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateProgram
public import ReasLib.Analysis.Convex.Bifunction.PerturbationSupremum
public import ReasLib.Analysis.Convex.Subdifferential.ConcaveCoordinate

public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Bifunction.CoordinateAdjoint
import ReasLib.Analysis.Convex.Bifunction.ObjectiveSections
import ReasLib.Analysis.Convex.Bifunction.PolyhedralMarginal
import ReasLib.Data.EReal.Supremum

/-!
# Kuhn–Tucker vectors for bifunctions

A Kuhn–Tucker vector for a concave program is a linear tilt for which the joint and marginal
suprema both equal the finite unperturbed value. Equivalently, the marginal is finite at zero
and the negative of the multiplier belongs to its concave subdifferential there.

For a convex bifunction the module also defines primal and dual Kuhn–Tucker vectors using
the primal marginal and the marginal of the concave adjoint. For a closed convex bifunction,
the negative of a primal multiplier maximizes the unperturbed dual objective, and a dual
multiplier minimizes the unperturbed primal objective. For a closed proper convex bifunction
with a polyhedral concave adjoint, finiteness of the adjoint marginal at zero gives a tilt
whose supremum equals that value.
-/

open scoped Matrix

namespace Bifunction

/-- A multiplier `uStar` is a Kuhn–Tucker vector for a concave bifunction `G` when the
suprema of the tilted perturbation function and the tilted bifunction agree, and their
common value is finite and equals the perturbation value at the origin. -/
@[expose] public noncomputable def IsKuhnTuckerVector {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) (uStar : Fin m → ℝ) :
    Prop :=
  let h := perturbationFunctionOfConcaveProgram G
  let perturbationSup : EReal :=
    sSup (Set.range fun u : Fin m → ℝ => (((uStar ⬝ᵥ u : ℝ) : EReal) + h u))
  let bifunctionSup : EReal :=
    sSup (Set.range fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      (((uStar ⬝ᵥ p.1 : ℝ) : EReal) + G.1 p.1 p.2))
  perturbationSup = bifunctionSup ∧ perturbationSup ≠ ⊤ ∧ perturbationSup ≠ ⊥ ∧
    perturbationSup = h 0

private lemma neg_mem_concaveSubdiff_zero_iff_le
    {m : ℕ} (h : (Fin m → ℝ) → EReal) (uStar : Fin m → ℝ) :
    (-uStar) ∈ concaveSubdifferentialAt h 0 ↔
      ∀ u : Fin m → ℝ, (((uStar ⬝ᵥ u : ℝ) : EReal) + h u) ≤ h 0 := by
  constructor
  · intro hu u
    -- Unfold the subgradient condition for the convex function `-h` at the origin.
    have hineq' : SatisfiesSubgradientInequality (fun z => -h z) 0 (dotProductEquiv ℝ (Fin m) uStar) := by
      simpa [concaveSubdifferentialAt, subgradientInequalitySet] using hu
    have hineq := hineq' u
    let a : EReal := (((uStar ⬝ᵥ u : ℝ) : EReal))
    have hle_sub : h u ≤ h 0 - a := by
      have hraw : -h 0 + a ≤ -h u := by
        simpa [a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hineq
      have hneg : h u ≤ -(a + -h 0) := by
        simpa [a, add_comm, add_left_comm, add_assoc] using (EReal.le_neg).2 hraw
      have hneg_add : -(a + -h 0) = -a + h 0 := by
        have ha_bot : a ≠ (⊥ : EReal) := by simp [a]
        have ha_top : a ≠ (⊤ : EReal) := by simp [a]
        calc
          -(a + -h 0) = -a - (-h 0) :=
            EReal.neg_add (Or.inl ha_bot) (Or.inl ha_top)
          _ = -a + h 0 := by simp [sub_eq_add_neg]
      rw [hneg_add] at hneg
      simpa [a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hneg
    have h1 : a ≠ (⊥ : EReal) ∨ h 0 ≠ (⊥ : EReal) := Or.inl (by simp [a])
    have h2 : a ≠ (⊤ : EReal) ∨ h 0 ≠ (⊤ : EReal) := Or.inl (by simp [a])
    have hadd_le : h u + a ≤ h 0 :=
      (EReal.le_sub_iff_add_le (a := h u) (b := a) (c := h 0) h1 h2).1 hle_sub
    simpa [a, add_comm, add_left_comm, add_assoc] using hadd_le
  · intro hu
    -- Repackage the supporting inequality as the defining subgradient inequality at `0`.
    have hineq' : SatisfiesSubgradientInequality (fun z => -h z) 0 (dotProductEquiv ℝ (Fin m) uStar) := by
      intro u
      have hineq := hu u
      let a : EReal := (((uStar ⬝ᵥ u : ℝ) : EReal))
      have h1 : a ≠ (⊥ : EReal) ∨ h 0 ≠ (⊥ : EReal) := Or.inl (by simp [a])
      have h2 : a ≠ (⊤ : EReal) ∨ h 0 ≠ (⊤ : EReal) := Or.inl (by simp [a])
      have hle_sub : h u ≤ h 0 - a :=
        (EReal.le_sub_iff_add_le (a := h u) (b := a) (c := h 0) h1 h2).2
          (by simpa [a, add_comm, add_left_comm, add_assoc] using hineq)
      have hraw : h u ≤ -(a + -h 0) := by
        have hneg_add : -(a + -h 0) = -a + h 0 := by
          have ha_bot : a ≠ (⊥ : EReal) := by simp [a]
          have ha_top : a ≠ (⊤ : EReal) := by simp [a]
          calc
            -(a + -h 0) = -a - (-h 0) :=
              EReal.neg_add (Or.inl ha_bot) (Or.inl ha_top)
            _ = -a + h 0 := by simp [sub_eq_add_neg]
        rw [hneg_add]
        simpa [a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hle_sub
      have hmon : a + -h 0 ≤ -h u := (EReal.le_neg).1 hraw
      simpa [a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hmon
    simpa [concaveSubdifferentialAt, subgradientInequalitySet] using hineq'

/-- For a concave bifunction with perturbation function `h`, a multiplier `uStar` is a
Kuhn–Tucker vector exactly when `h 0` is finite and `-uStar` is a concave supporting slope
of `h` at the origin. -/
public theorem isKuhnTuckerVector_iff_neg_mem_concaveSubdifferential_zero {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G})
    (uStar : Fin m → ℝ) :
    IsKuhnTuckerVector G uStar ↔
      let h := perturbationFunctionOfConcaveProgram G
      h 0 ≠ ⊤ ∧ h 0 ≠ ⊥ ∧ (-uStar) ∈ concaveSubdifferentialAt h 0 := by
  let h := perturbationFunctionOfConcaveProgram G
  let S : EReal := sSup (Set.range fun u : Fin m → ℝ => ((uStar ⬝ᵥ u : ℝ) : EReal) + h u)
  have hprod : (sSup (Set.range fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      ((uStar ⬝ᵥ p.1 : ℝ) : EReal) + G.1 p.1 p.2)) = S := by
    simpa only [S, h, sSup_range, perturbationFunctionOfConcaveProgram,
      concaveProgramAssociatedWith] using iSup_prod_add_left G.1 (fun u ↦ uStar ⬝ᵥ u)
  change (S = _ ∧ S ≠ ⊤ ∧ S ≠ ⊥ ∧ S = h 0) ↔
    h 0 ≠ ⊤ ∧ h 0 ≠ ⊥ ∧ (-uStar) ∈ concaveSubdifferentialAt h 0
  rw [hprod, neg_mem_concaveSubdiff_zero_iff_le]
  constructor
  · rintro ⟨_, hTop, hBot, hEq⟩
    refine ⟨by simpa only [hEq] using hTop, by simpa only [hEq] using hBot, fun u => ?_⟩
    rw [← hEq]
    exact le_sSup ⟨u, rfl⟩
  · rintro ⟨hTop, hBot, hbound⟩
    have hzero : h 0 ≤ S := by
      have hterm : ((uStar ⬝ᵥ (0 : Fin m → ℝ) : ℝ) : EReal) + h 0 ≤ S :=
        le_sSup ⟨0, rfl⟩
      simpa using hterm
    have hEq : S = h 0 := le_antisymm (sSup_le (by rintro _ ⟨u, rfl⟩; exact hbound u)) hzero
    exact ⟨rfl, by simpa only [hEq] using hTop, by simpa only [hEq] using hBot, hEq⟩

/-- If the adjoint of a closed proper convex bifunction is polyhedral concave and its
supremum marginal is finite at zero, a linear tilt makes zero a global maximizer,
with the same finite supremum. -/
public theorem exists_dualKuhnTucker_of_polyhedralAdjoint {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (_hProper : ProperConvexBifunction F.1)
    (hPolyDual : PolyhedralConcaveBifunction (adjointOfConvexBifunction ⟨F.1, F.2.1⟩)) :
    let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)
    q 0 ≠ ⊤ ∧ q 0 ≠ ⊥ →
      ∃ x : Fin n → ℝ,
        let value := sSup (Set.range fun xStar : Fin n → ℝ =>
          ((x ⬝ᵥ xStar : ℝ) : EReal) + q xStar)
        value ≠ ⊤ ∧ value ≠ ⊥ ∧ value = q 0 := by
  dsimp only
  intro hFinite
  let A := adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩
  let q := concaveProgramAssociatedWith A
  let G := fun (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) => -A.1 xStar uStar
  have hMarginal (xStar : Fin n → ℝ) : marginalValue G xStar = -q xStar := by
    simpa [marginalValue, G, q, concaveProgramAssociatedWith, sInf_range, sSup_range] using
      (congrArg Neg.neg (ereal_iSup_neg_eq_neg_iInf (fun uStar => -A.1 xStar uStar))).symm
  obtain ⟨x, hx⟩ := exists_multiplier_of_polyhedralGraph G hPolyDual.2 (by
    rw [hMarginal]
    simpa using And.intro hFinite.2 hFinite.1)
  have hBound (xStar : Fin n → ℝ) :
      (((-x) ⬝ᵥ xStar : ℝ) : EReal) + q xStar ≤ q 0 := by
    have hLower := hx.2.2 xStar
    rw [hMarginal, hMarginal, dotProductEquiv_apply_apply] at hLower
    have hNeg := EReal.neg_le_neg_iff.mpr hLower
    rw [EReal.neg_add (Or.inr (by simp)) (Or.inr (by simp))] at hNeg
    simpa [sub_eq_add_neg, add_comm, dotProduct_comm] using hNeg
  have hEq : sSup (Set.range fun xStar : Fin n → ℝ =>
      (((-x) ⬝ᵥ xStar : ℝ) : EReal) + q xStar) = q 0 := by
    refine le_antisymm (sSup_le (by rintro _ ⟨xStar, rfl⟩; exact hBound xStar)) ?_
    exact le_sSup ⟨0, by simp⟩
  exact ⟨-x, hEq.trans_ne hFinite.1, hEq.trans_ne hFinite.2, hEq⟩

/-- A primal Kuhn–Tucker vector makes the shifted marginal and shifted joint infima
agree at the finite unperturbed primal value. -/
@[expose] public noncomputable def IsPrimalKuhnTuckerVector {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (uStar : Fin m → ℝ) : Prop :=
  let p := convexProgramAssociatedWith F.1
  let shifted := sInf (Set.range fun u : Fin m → ℝ => p u - ((u ⬝ᵥ uStar : ℝ) : EReal))
  let joint := sInf (Set.range fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
    F.1 z.1 z.2 - ((z.1 ⬝ᵥ uStar : ℝ) : EReal))
  shifted = joint ∧ shifted ≠ ⊤ ∧ shifted ≠ ⊥ ∧ shifted = p 0

/-- A dual Kuhn–Tucker vector makes the supremum of the tilted adjoint marginal finite
and equal to its unperturbed value. -/
@[expose] public noncomputable def IsDualKuhnTuckerVector {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (x : Fin n → ℝ) : Prop :=
  let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)
  let tilted := sSup (Set.range fun xStar : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) + q xStar)
  tilted ≠ ⊤ ∧ tilted ≠ ⊥ ∧ tilted = q 0

private theorem dual_value_le_primal_value {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F) 0 ≤
      convexProgramAssociatedWith F.1 0 := by
  apply sSup_le
  rintro _ ⟨uStar, rfl⟩
  apply le_sInf
  rintro _ ⟨x, rfl⟩
  change adjointOfConvexBifunction F 0 uStar ≤ F.1 0 x
  unfold adjointOfConvexBifunction
  simpa using sInf_le (Set.mem_range_self ((0 : Fin m → ℝ), x) :
    _ ∈ Set.range fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
      F.1 z.1 z.2 - ((z.2 ⬝ᵥ (0 : Fin n → ℝ) : ℝ) : EReal) + ((z.1 ⬝ᵥ uStar : ℝ) : EReal))

/-- The negative of a primal Kuhn–Tucker vector maximizes the unperturbed adjoint
objective of a closed convex bifunction. -/
public theorem neg_dualOptimal_of_primalKuhnTucker {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    {uStar : Fin m → ℝ} (huStar : IsPrimalKuhnTuckerVector ⟨F.1, F.2.1⟩ uStar) :
    let A := adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩
    (-uStar) ∈ {u | A.1 0 u = concaveProgramAssociatedWith A 0} := by
  intro A
  obtain ⟨hJoint, _, _, hValue⟩ := huStar
  have hSlice : A.1 0 (-uStar) = convexProgramAssociatedWith F.1 0 := by
    change adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 (-uStar) = _
    rw [← hValue, hJoint]
    simp [adjointOfConvexBifunction, sub_eq_add_neg]
  change A.1 0 (-uStar) = concaveProgramAssociatedWith A 0
  refine le_antisymm (le_sSup (Set.mem_range_self (-uStar))) ?_
  rw [hSlice]
  exact dual_value_le_primal_value ⟨F.1, F.2.1⟩

/-- A dual Kuhn–Tucker vector minimizes the unperturbed primal objective of a closed
convex bifunction. -/
public theorem primalOptimal_of_dualKuhnTucker {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    {x : Fin n → ℝ} (hx : IsDualKuhnTuckerVector ⟨F.1, F.2.1⟩ x) :
    x ∈ {y | F.1 0 y = ⨅ z : Fin n → ℝ, F.1 0 z} := by
  let C : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F} := ⟨F.1, F.2.1⟩
  let A := adjointOfConvexBifunctionAsConcave C
  let q := concaveProgramAssociatedWith A
  obtain ⟨hTop, hBot, hValue⟩ := hx
  by_cases hProper : ProperConvexBifunction F.1
  · have hSection := ((objectiveSection_conjugacies C).2.2 ⟨F.2, hProper⟩).1
    have hEq : F.1 0 x = q 0 := by
      rw [← congrFun hSection x]
      simpa only [ERealConvex.fenchelConjugate, sub_eq_add_neg, neg_neg, dotProduct_comm] using hValue
    change F.1 0 x = ⨅ z : Fin n → ℝ, F.1 0 z
    rw [← sInf_range]
    exact le_antisymm (hEq.le.trans (dual_value_le_primal_value C))
      (sInf_le (Set.mem_range_self x))
  · by_cases hGraphBot : ∃ u : Fin m → ℝ, ∃ y : Fin n → ℝ, F.1 u y = ⊥
    · obtain ⟨u, y, hy⟩ := hGraphBot
      have hAdj (v : Fin m → ℝ) : A.1 0 v = ⊥ := by
        change adjointOfConvexBifunction C 0 v = ⊥
        unfold adjointOfConvexBifunction
        apply bot_unique
        simpa [C, hy] using sInf_le (Set.mem_range_self (u, y) :
          _ ∈ Set.range fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
            C.1 z.1 z.2 - ((z.2 ⬝ᵥ (0 : Fin n → ℝ) : ℝ) : EReal) + ((z.1 ⬝ᵥ v : ℝ) : EReal))
      have hq : q 0 = ⊥ := by simp [q, concaveProgramAssociatedWith, hAdj]
      exact (hBot (hValue.trans hq)).elim
    · have hAllTop : F.1 = fun _ _ => ⊤ := by
        funext u y
        have h := convexGraph_values_top_or_bot_of_closed_not_proper F.2 hProper (Fin.append u y)
        have h' : F.1 u y = ⊤ ∨ F.1 u y = ⊥ := by
          simpa [bifunctionGraphFunction] using h
        exact h'.resolve_right (fun hy => hGraphBot ⟨u, y, hy⟩)
      have hAdj (v : Fin m → ℝ) : A.1 0 v = ⊤ := by
        change adjointOfConvexBifunction C 0 v = ⊤
        simp [C, adjointOfConvexBifunction, hAllTop]
      have hq : q 0 = ⊤ := by simp [q, concaveProgramAssociatedWith, hAdj]
      exact (hTop (hValue.trans hq)).elim

/-- For a closed convex bifunction whose two marginals agree with their respective
closures at zero, primal and dual Kuhn–Tucker vectors attain the opposite optimal
values, with a sign reversal on the primal multiplier. -/
public theorem kuhnTucker_attainment_of_normality {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (_hP : convexFunctionClosure (convexProgramAssociatedWith F.1) 0 =
      convexProgramAssociatedWith F.1 0)
    (_hPStar : let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)
      concaveClosure q 0 = q 0)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    (IsPrimalKuhnTuckerVector ⟨F.1, F.2.1⟩ uStar →
      -uStar ∈ {u | adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 u =
        concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩) 0}) ∧
    (IsDualKuhnTuckerVector ⟨F.1, F.2.1⟩ x →
      x ∈ {y | F.1 0 y = ⨅ z : Fin n → ℝ, F.1 0 z}) :=
  ⟨neg_dualOptimal_of_primalKuhnTucker F, primalOptimal_of_dualKuhnTucker F⟩

end Bifunction
