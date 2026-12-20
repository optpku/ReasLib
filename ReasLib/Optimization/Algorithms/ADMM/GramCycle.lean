/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.GramRealization
public import ReasLib.LinearAlgebra.Matrix.CyclicBlocks
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle

/-!
# Gram matrix feasibility for ADMM projection cycles

Gram feasibility requires a positive semidefinite block-circulant matrix
and two families of linear support inequalities against the origin and
the other cyclic phases. Square-root realization turns Gram pairings
into Euclidean inner products. For a positive step and at least two
phases, feasibility of a positive semidefinite block-circulant matrix
is equivalent to the projection-cycle conditions on its realized vectors.
-/

@[expose] public section

namespace ConsensusADMM

universe u v

noncomputable section

namespace GramCycle

/-- The real Euclidean inner product of realized vectors is their matrix Gram pairing. -/
private lemma gramMap_realInner {N : ℕ}
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ) (hG : G.PosSemidef)
    (z w : (Fin 2 × Fin N) → ℝ) :
    inner ℝ (Matrix.gramRealization G z) (Matrix.gramRealization G w) = Matrix.gramPairing z w G := by
  -- Commute the real inner product so its coordinate dot product has the desired order.
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Matrix.dotProduct_gramRealization G hG z w

/-- A linear map carries a residual family to the residual family of the mapped data. -/
private lemma mapResidualFamily {N : ℕ} {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (γ : ℝ) (ν : ZMod N → E) :
    (fun i ↦ L (ProjectionCycle.residual γ ν i)) =
      ProjectionCycle.residual γ (fun i ↦ L (ν i)) := by
  -- Move the linear map through the residual's scalar multiple and difference.
  ext i
  rw [ProjectionCycle.residual_apply, ProjectionCycle.residual_apply,
    LinearMap.map_smul, LinearMap.map_sub]

/-- A linear map carries a first-vertex family to that of the mapped data. -/
private lemma mapXVertexFamily {N : ℕ} {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (γ : ℝ) (η ν : ZMod N → E) :
    (fun i ↦ L (ProjectionCycle.xVertex γ η ν i)) =
      ProjectionCycle.xVertex γ (fun i ↦ L (η i)) (fun i ↦ L (ν i)) := by
  -- Move the linear map through the vertex sum and use residual naturality.
  ext i
  rw [ProjectionCycle.xVertex_apply, ProjectionCycle.xVertex_apply, LinearMap.map_add,
    congrFun (mapResidualFamily L γ ν) i]

/-- A linear map carries a first-normal family to that of the mapped data. -/
private lemma mapFirstNormalFamily {N : ℕ} {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (γ : ℝ) (η ν : ZMod N → E) :
    (fun i ↦ L (ProjectionCycle.firstNormal γ η ν i)) =
      ProjectionCycle.firstNormal γ (fun i ↦ L (η i)) (fun i ↦ L (ν i)) := by
  -- Move the map through both differences and use first-vertex naturality.
  ext i
  rw [ProjectionCycle.firstNormal_apply, ProjectionCycle.firstNormal_apply,
    LinearMap.map_sub, LinearMap.map_sub, congrFun (mapXVertexFamily L γ η ν) i]

/-- A linear map carries a second-normal family to that of the mapped data. -/
private lemma mapSecondNormalFamily {N : ℕ} {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (γ : ℝ) (ν : ZMod N → E) :
    (fun i ↦ L (ProjectionCycle.secondNormal γ ν i)) =
      ProjectionCycle.secondNormal γ (fun i ↦ L (ν i)) := by
  -- Move the map through the normal sum and use residual naturality.
  ext i
  rw [ProjectionCycle.secondNormal_apply, ProjectionCycle.secondNormal_apply,
    LinearMap.map_add, congrFun (mapResidualFamily L γ ν) i]

/-- The standard first-block coefficient vector indexed by a cyclic phase. -/
def standardEta {N : ℕ} (i : ZMod N) : (Fin 2 × Fin N) → ℝ :=
  fun p ↦ if p.1 = 0 ∧ (p.2 : ZMod N) = i then 1 else 0

/-- Coordinate formula for a standard first-block coefficient vector. -/
theorem standardEta_apply {N : ℕ} (i : ZMod N) (p : Fin 2 × Fin N) :
    standardEta i p = if p.1 = 0 ∧ (p.2 : ZMod N) = i then 1 else 0 := by
  -- Evaluate the standard first-block coordinate vector.
  rfl

/-- The standard second-block coefficient vector indexed by a cyclic phase. -/
def standardNu {N : ℕ} (i : ZMod N) : (Fin 2 × Fin N) → ℝ :=
  fun p ↦ if p.1 = 1 ∧ (p.2 : ZMod N) = i then 1 else 0

/-- Coordinate formula for a standard second-block coefficient vector. -/
theorem standardNu_apply {N : ℕ} (i : ZMod N) (p : Fin 2 × Fin N) :
    standardNu i p = if p.1 = 1 ∧ (p.2 : ZMod N) = i then 1 else 0 := by
  -- Evaluate the standard second-block coordinate vector.
  rfl

/-- Gram-linear support against the origin and every distinct cyclic phase. -/
def Supports {N : ℕ}
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ)
    (p n : ZMod N → (Fin 2 × Fin N) → ℝ) : Prop :=
  ∀ i, 0 ≤ Matrix.gramPairing (n i) (p i) G ∧
    ∀ j, j ≠ i → 0 ≤ Matrix.gramPairing (n i) (p i - p j) G

/-- Gram support is the origin inequality together with every distinct-phase inequality. -/
theorem supports_iff {N : ℕ}
    {G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ}
    {p n : ZMod N → (Fin 2 × Fin N) → ℝ} :
    Supports G p n ↔
      ∀ i, 0 ≤ Matrix.gramPairing (n i) (p i) G ∧
        ∀ j, j ≠ i → 0 ≤ Matrix.gramPairing (n i) (p i - p j) G := by
  -- Expose the origin and distinct-phase inequalities in the support predicate.
  rfl

/-- A Gram support family is the geometric nonself-support family after canonical realization. -/
theorem supports_map_iff {N : ℕ}
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ)
    (hG : G.PosSemidef) (p n : ZMod N → (Fin 2 × Fin N) → ℝ) :
    Supports G p n ↔
      ProjectionCycle.NonselfSupports (fun i ↦ Matrix.gramRealization G (p i))
        (fun i ↦ Matrix.gramRealization G (n i)) := by
  -- Compare the two predicates pointwise using the square-root Gram identity.
  rw [supports_iff, ProjectionCycle.nonselfSupports_iff]
  constructor
  · intro hs i
    rcases hs i with ⟨horigin, hdistinct⟩
    constructor
    · rwa [gramMap_realInner G hG]
    · intro j hji
      rw [← (Matrix.gramRealization G).map_sub, gramMap_realInner G hG]
      exact hdistinct j hji
  · intro hs i
    rcases hs i with ⟨horigin, hdistinct⟩
    constructor
    · rwa [gramMap_realInner G hG] at horigin
    · intro j hji
      have hsupport := hdistinct j hji
      rw [← (Matrix.gramRealization G).map_sub, gramMap_realInner G hG] at hsupport
      exact hsupport

/-- Positive semidefiniteness, cyclic invariance, and both standard Gram support families. -/
structure Feasible {N : ℕ} (γ : ℝ)
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ) : Prop where
  posSemidef : G.PosSemidef
  cyclic : Matrix.IsBlockCirculant G
  firstSupports :
    Supports G (ProjectionCycle.xVertex γ standardEta standardNu)
      (ProjectionCycle.firstNormal γ standardEta standardNu)
  secondSupports : Supports G standardEta (ProjectionCycle.secondNormal γ standardNu)

/-- Construct Gram feasibility from its semidefinite, cyclic, and support conditions. -/
def Feasible.ofConditions {N : ℕ} {γ : ℝ}
    {G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ}
    (posSemidef : G.PosSemidef) (cyclic : Matrix.IsBlockCirculant G)
    (firstSupports : Supports G (ProjectionCycle.xVertex γ standardEta standardNu)
      (ProjectionCycle.firstNormal γ standardEta standardNu))
    (secondSupports : Supports G standardEta (ProjectionCycle.secondNormal γ standardNu)) :
    Feasible γ G :=
  { posSemidef := posSemidef
    cyclic := cyclic
    firstSupports := firstSupports
    secondSupports := secondSupports }

/-- The defining semidefinite, cyclic, and two support conditions of Gram feasibility. -/
theorem feasible_iff {N : ℕ} (γ : ℝ)
    {G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ} :
    Feasible γ G ↔
      G.PosSemidef ∧ Matrix.IsBlockCirculant G ∧
        Supports G (ProjectionCycle.xVertex γ standardEta standardNu)
          (ProjectionCycle.firstNormal γ standardEta standardNu) ∧
        Supports G standardEta (ProjectionCycle.secondNormal γ standardNu) := by
  -- Split and reassemble the four fields of Gram feasibility.
  constructor
  · intro h
    exact ⟨h.posSemidef, h.cyclic, h.firstSupports, h.secondSupports⟩
  · rintro ⟨hG, hcyclic, hfirst, hsecond⟩
    exact Feasible.ofConditions hG hcyclic hfirst hsecond

/-- Gram feasibility is equivalent to the projection-cycle conditions after square-root
realization under the positive-semidefinite and cyclic hypotheses. -/
theorem feasible_iff_isProjectionCycle {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (hγ : 0 < γ)
    (G : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ)
    (hG : G.PosSemidef) (hcyclic : Matrix.IsBlockCirculant G) :
    Feasible γ G ↔
      IsProjectionCycle γ (fun i ↦ Matrix.gramRealization G (standardEta i))
        (fun i ↦ Matrix.gramRealization G (standardNu i)) := by
  -- Remove the fixed semidefinite and cyclic fields, leaving the two support families.
  rw [feasible_iff, isProjectionCycle_iff]
  have hxVertex := mapXVertexFamily (Matrix.gramRealization G) γ standardEta standardNu
  have hfirstNormal := mapFirstNormalFamily (Matrix.gramRealization G) γ standardEta standardNu
  have hsecondNormal := mapSecondNormalFamily (Matrix.gramRealization G) γ standardNu
  constructor
  · rintro ⟨_, _, hfirst, hsecond⟩
    constructor
    · rw [supports_map_iff G hG] at hfirst
      simpa only [hxVertex, hfirstNormal] using hfirst
    · rw [supports_map_iff G hG] at hsecond
      simpa only [hsecondNormal] using hsecond
  · rintro ⟨hfirst, hsecond⟩
    refine ⟨hG, hcyclic, ?_, ?_⟩
    · rw [supports_map_iff G hG]
      simpa only [hxVertex, hfirstNormal] using hfirst
    · rw [supports_map_iff G hG]
      simpa only [hsecondNormal] using hsecond

end GramCycle

end

end ConsensusADMM
