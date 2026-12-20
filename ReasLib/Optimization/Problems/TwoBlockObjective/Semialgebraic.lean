/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.TwoBlockObjective
public import ReasLib.Analysis.KurdykaLojasiewicz.Semialgebraic
public import ReasLib.Analysis.KurdykaLojasiewicz.Isometry
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import ReasLib.Analysis.KurdykaLojasiewicz.SemialgebraicPower
import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Operations

/-!
# Semialgebraic two-block objectives

An isometry identifies the concatenated Euclidean coordinates with the
ℓ² product of the two blocks. In these coordinates, semialgebraicity
of the two block terms and their coupling gives a semialgebraic finite
graph for their sum.

For proper lower semicontinuous block terms and a continuously
differentiable coupling, the module gives the Kurdyka–Łojasiewicz
property and a power desingularizer at each point in the domain of the
limiting subdifferential.
-/

public section

/-- The Euclidean coordinates indexed by `Fin (n + m)`
identify isometrically with the ℓ² product of the two PALM blocks. -/
@[expose] noncomputable def PALM.finBlockIsometry (n m : ℕ) :
    EuclideanSpace ℝ (Fin (n + m)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  -- Relabel the finite coordinates as a sum before splitting the two blocks.
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ ↦ ℝ))

/-- The two block restrictions of a relabeled
coordinate vector give the components of the PALM block isometry. -/
lemma PALM.finBlockIsometry_apply {n m : ℕ} (z : Fin (n + m) → ℝ) :
    WithLp.ofLp (finBlockIsometry n m (WithLp.toLp 2 z)) =
      (WithLp.toLp 2 ((z ∘ finSumFinEquiv) ∘ Sum.inl),
        WithLp.toLp 2 ((z ∘ finSumFinEquiv) ∘ Sum.inr)) := by
  -- The two components are the defining coordinate restrictions of the isometries.
  rfl

/-- In Euclidean coordinates, the two-block objective has a semialgebraic finite graph
when the two block terms and the coupling have semialgebraic finite graphs. -/
private lemma PALM.isSemialgebraic_objective_comp_finBlockIsometry {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hfSemialgebraic : Function.isSemialgebraic (f ∘ WithLp.toLp 2))
    (hgSemialgebraic : Function.isSemialgebraic (g ∘ WithLp.toLp 2))
    (hHSemialgebraic : Function.isSemialgebraic (fun z : Sum (Fin n) (Fin m) → ℝ ↦
      (H (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) : WithTop ℝ))) :
    Function.isSemialgebraic
      (((PALM.objective f g H ∘ WithLp.ofLp) ∘ PALM.finBlockIsometry n m) ∘ WithLp.toLp 2) := by
  let e := PALM.finBlockIsometry n m
  let σ := (PALM.objective f g H ∘ WithLp.ofLp) ∘ e
  -- Pull the three finite graphs back to the same block coordinates.
  let F := fun z : Sum (Fin n) (Fin m) → ℝ ↦ f (WithLp.toLp 2 (z ∘ Sum.inl))
  let G := fun z : Sum (Fin n) (Fin m) → ℝ ↦ g (WithLp.toLp 2 (z ∘ Sum.inr))
  let K := fun z : Sum (Fin n) (Fin m) → ℝ ↦
    (H (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) : WithTop ℝ)
  have hF : Function.isSemialgebraic F :=
    Function.isSemialgebraic_comp_coordinates hfSemialgebraic Sum.inl
  have hG : Function.isSemialgebraic G :=
    Function.isSemialgebraic_comp_coordinates hgSemialgebraic Sum.inr
  -- Relabel graph membership using the same coordinate equivalence as the isometry.
  have hcoordinates : (σ ∘ WithLp.toLp 2) =
      fun z ↦ (F (z ∘ finSumFinEquiv) + G (z ∘ finSumFinEquiv) + K (z ∘ finSumFinEquiv)) := by
    funext z
    simp only [σ, e, Function.comp_apply, PALM.finBlockIsometry_apply]
    rfl
  change Function.isSemialgebraic (σ ∘ WithLp.toLp 2)
  rw [hcoordinates]
  exact Function.isSemialgebraic_comp_coordinates
    (Function.isSemialgebraic_add (Function.isSemialgebraic_add hF hG) hHSemialgebraic) finSumFinEquiv

/-- The two-block objective with proper lower semicontinuous block terms and a C¹ coupling
has the Kurdyka–Łojasiewicz property on the ℓ² product when all three terms have
semialgebraic finite graphs in the block coordinates. -/
theorem PALM.isKL_of_semialgebraic {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
    (hfSemialgebraic : Function.isSemialgebraic (f ∘ WithLp.toLp 2))
    (hgSemialgebraic : Function.isSemialgebraic (g ∘ WithLp.toLp 2))
    (hHSemialgebraic : Function.isSemialgebraic (fun z : Sum (Fin n) (Fin m) → ℝ ↦
      (H (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) : WithTop ℝ))) :
    KurdykaLojasiewicz.IsKL (fun point : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) ↦ PALM.objective f g H (WithLp.ofLp point)) := by
  -- Pull the objective back to Euclidean coordinates using the block isometry.
  let e := PALM.finBlockIsometry n m
  refine (KurdykaLojasiewicz.isKL_comp_linearIsometryEquiv_iff e _).mp ?_
  exact KurdykaLojasiewicz.isKL_of_semialgebraic
    (PALM.isSemialgebraic_objective_comp_finBlockIsometry f g H
      hfSemialgebraic hgSemialgebraic hHSemialgebraic)

open PALM KurdykaLojasiewicz

/-- For proper lower semicontinuous block terms and a C¹ coupling with semialgebraic
finite graphs, the two-block objective admits a power KL desingularizer at every
point in its limiting subdifferential domain. The coefficient `c > 0` and exponent
parameter `θ ∈ [0, 1)` in `fun s ↦ c * Real.rpow s (1 - θ)` may depend on the point. -/
theorem PALM.power_kl_at_of_semialgebraic {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
    (hfSemialgebraic : Function.isSemialgebraic (f ∘ WithLp.toLp 2))
    (hgSemialgebraic : Function.isSemialgebraic (g ∘ WithLp.toLp 2))
    (hHSemialgebraic : Function.isSemialgebraic (fun z : Sum (Fin n) (Fin m) → ℝ ↦
      (H (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) : WithTop ℝ)))
    (center : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hDom : (Subdifferential.limitingOnDomain (objective f g H ∘ WithLp.ofLp) center).Nonempty) :
    ∃ c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      AtWith (WithBot.some ∘ objective f g H ∘ WithLp.ofLp) center
        (fun s ↦ c * Real.rpow s (1 - θ)) := by
  let e := PALM.finBlockIsometry n m
  let σ := (objective f g H ∘ WithLp.ofLp) ∘ e
  have hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2) :=
    PALM.isSemialgebraic_objective_comp_finBlockIsometry f g H
      hfSemialgebraic hgSemialgebraic hHSemialgebraic
  -- Refine the original witness in Euclidean coordinates, then transport it back unchanged.
  obtain ⟨φ, hφ⟩ := (PALM.isKL_of_semialgebraic f g H hfProper hfLsc hgProper hgLsc hH
    hfSemialgebraic hgSemialgebraic hHSemialgebraic).atPoint hDom
  let objectiveLift : WithLp 2 _ → EReal := WithBot.some ∘ objective f g H ∘ WithLp.ofLp
  have hAtImage : AtWith objectiveLift (e (e.symm center)) φ := by
    rw [e.apply_symm_apply center]
    exact hφ
  have hPull : AtWith (WithBot.some ∘ σ) (e.symm center) φ := hAtImage.compLinearIsometryEquiv e
  obtain ⟨c, θ, hc, hθ, hPower⟩ := hPull.exists_power_of_semialgebraic hσ
  refine ⟨c, θ, hc, hθ, ?_⟩
  have hComp : (WithBot.some ∘ σ) ∘ e.symm = objectiveLift := by
    funext point
    exact congrArg objectiveLift (e.apply_symm_apply point)
  have hBack := hPower.compLinearIsometryEquiv e.symm
  exact Eq.mp (congrArg (fun F ↦ AtWith F center (fun t : ℝ ↦ c * t ^ (1 - θ))) hComp) hBack
