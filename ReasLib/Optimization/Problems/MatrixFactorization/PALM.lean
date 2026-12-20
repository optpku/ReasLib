/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.MatrixFactorization
public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALMConvergence

/-!
# PALM convergence for constrained matrix factorization

The two block constraints are the sets of entrywise nonnegative factors satisfying
their respective regularizer bounds. In Euclidean entry coordinates, their
indicators give the nonsmooth terms in proximal alternating linearized
minimization (PALM).

The module specializes PALM convergence to this objective. A bounded run under
the stated regularity, gradient, step size, and Kurdyka–Łojasiewicz hypotheses
converges to a limiting critical point in the corresponding ℓ² product.
-/

public section

open PALM
open scoped Topology

/-- The two-block objective is nonnegative when both block terms and the coupling
are pointwise nonnegative. -/
private lemma PALM.objective_nonneg {p q : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin q) → WithTop ℝ}
    {H : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (hH : ∀ entries, 0 ≤ H entries) :
    ∀ entries, 0 ≤ objective f g H entries := by
  -- At each pair the objective is a sum of three nonnegative values.
  rintro ⟨left, right⟩
  rw [objective_apply]
  exact add_nonneg (add_nonneg (hf left) (hg right)) (WithTop.coe_nonneg.mpr (hH (left, right)))

/-- For hard-constrained matrix factorization, a bounded PALM run satisfying
the stated regularity, gradient, step-size, and Kurdyka–Łojasiewicz hypotheses
converges in Euclidean entry coordinates. The lift of its limit to the ℓ²
product is a limiting critical point of the constrained objective. The
objective identity in entry coordinates uses the nonnegative cone intersected
with the regularizer sublevel in each block. -/
theorem Matrix.tendsto_constrained_critical {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (α β : ℝ) (hRank : r < min m n)
    (hR₁ : LowerSemicontinuous R₁) (hR₂ : LowerSemicontinuous R₂)
    (hZero : ∀ U V, d U V = 0 ↔ U = V) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let entryEquiv (rows cols : ℕ) :
        Matrix (Fin rows) (Fin cols) ℝ ≃ EuclideanSpace ℝ (Fin (rows * cols)) :=
      (Equiv.curry (Fin rows) (Fin cols) ℝ).symm.trans
        ((Equiv.piCongrLeft' (fun _ ↦ ℝ) finProdFinEquiv).trans (WithLp.equiv 2 _).symm)
    let Left := EuclideanSpace ℝ (Fin (m * r))
    let Right := EuclideanSpace ℝ (Fin (r * n))
    let Data := EuclideanSpace ℝ (Fin (m * n))
    let leftEntries := entryEquiv m r
    let rightEntries := entryEquiv r n
    let dataEntries := entryEquiv m n
    let decode := fun entries : Left × Right ↦
      (leftEntries.symm entries.1, rightEntries.symm entries.2)
    let leftFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₁ ⁻¹' Set.Iic (WithTop.some α))
    let rightFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₂ ⁻¹' Set.Iic (WithTop.some β))
    let f := leftFeasible.indicatorTop ∘ leftEntries.symm
    let g := rightFeasible.indicatorTop ∘ rightEntries.symm
    let H := fun entries ↦ (d A ((decode entries).1 * (decode entries).2) : ℝ)
    let Ψ := fun point : WithLp 2 (Left × Right) ↦
      Matrix.constrainedObjective A R₁ R₂ d α β (decode point.ofLp)
    ∀ (L₁ : Right → NNReal) (L₂ : Left → NNReal) (γ₁ γ₂ : ℝ)
      (s₀ : Left × Right) (z : ℕ → Left × Right)
      (hAssumption1 : ObjectiveAssumptions f g H)
      (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
      (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
      (hModuliX : NNReal.HasPositiveIntervalBounds (fun k ↦ L₁ (z k).2))
      (hModuliY : NNReal.HasPositiveIntervalBounds (fun k ↦ L₂ (z k).1))
      (hJoint : ReasLib.HasLipschitzGradientOnBounded (fun point : WithLp 2 (Left × Right) ↦ H point.ofLp))
      (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
      (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z)
      (hLossKL : KurdykaLojasiewicz.IsKL (fun point : WithLp 2 (Data × Data) ↦
        WithTop.some (d (dataEntries.symm point.ofLp.1) (dataEntries.symm point.ofLp.2) : ℝ)))
      (hR₁KL : KurdykaLojasiewicz.IsKL (R₁ ∘ leftEntries.symm))
      (hR₂KL : KurdykaLojasiewicz.IsKL (R₂ ∘ rightEntries.symm))
      (hBounded : Bornology.IsBounded (Set.range z)) (hKL : KurdykaLojasiewicz.IsKL Ψ),
      ∃ limit, Filter.Tendsto z Filter.atTop (𝓝 limit) ∧
        WithLp.toLp 2 limit ∈ Subdifferential.criticalSet (WithBot.some ∘ Ψ) := by
  intro entryEquiv Left Right Data leftEntries rightEntries dataEntries decode
    leftFeasible rightFeasible f g H Ψ L₁ L₂ γ₁ γ₂ s₀ z hAssumption1 hSliceX hSliceY
    hModuliX hModuliY hJoint hγ₁ hγ₂ hRun _hLossKL _hR₁KL _hR₂KL hBounded hKL
  -- Cancel the encoding in the matrix objective identity, then lift to the ℓ² product.
  let encode := leftEntries.prodCongr rightEntries
  have hEntries : Matrix.constrainedObjective A R₁ R₂ d α β ∘ encode.symm = objective f g H :=
    (encode.comp_symm_eq _ _).mpr (Matrix.constrainedObjective_eq A R₁ R₂ d α β
      hRank hR₁ hR₂ hZero hα hβ)
  have hCoordinates : Ψ = objective f g H ∘ WithLp.ofLp :=
    congrArg (fun energy ↦ energy ∘ WithLp.ofLp) hEntries
  -- Assumption 1 gives regularity; nonnegativity gives all three lower bounds.
  obtain ⟨⟨hfProper, hfLsc⟩, ⟨hgProper, hgLsc⟩, hSmooth⟩ :=
    (PALM.objectiveAssumptions_iff f g H).mp hAssumption1
  have hf : ∀ x, 0 ≤ f x := fun x ↦ leftFeasible.indicatorTop_nonneg (leftEntries.symm x)
  have hg : ∀ y, 0 ≤ g y := fun y ↦ rightFeasible.indicatorTop_nonneg (rightEntries.symm y)
  have hH : ∀ entries, 0 ≤ H entries := fun _ ↦ NNReal.coe_nonneg _
  have hfBelow : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.mpr hf⟩
  have hgBelow : BddBelow (Set.range g) := ⟨0, Set.forall_mem_range.mpr hg⟩
  have hObjectiveBelow : BddBelow (Set.range (objective f g H)) :=
    ⟨0, Set.forall_mem_range.mpr (PALM.objective_nonneg hf hg hH)⟩
  -- Apply PALM convergence using the assembled KL hypothesis in the lifted coordinates.
  have hLiftedKL : KurdykaLojasiewicz.IsKL
      (objective f g H ∘ (WithLp.ofLp : WithLp 2 (Left × Right) → Left × Right)) := by
    rwa [← hCoordinates]
  obtain ⟨limit, hTendsto, hCritical⟩ := PALM.tendsto_critical hfProper hfLsc hgProper hgLsc
    hSmooth hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY
    hJoint hγ₁ hγ₂ hRun hBounded hLiftedKL
  -- The same identity transfers criticality back without changing the limit.
  refine ⟨limit, hTendsto, ?_⟩
  rwa [hCoordinates]
