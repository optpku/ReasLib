/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic

/-!
# Finite cyclic configurations for consensus ADMM

Two indexed vector families and a positive multiplier step size determine
a cyclic configuration. The module defines the predecessor at each phase,
the residual, the primal vertices, and the normal vectors used to describe
projection conditions. Linear maps preserve these constructions, and the
comparison set at a phase consists of the origin and vertices at the other
phases.
-/

@[expose] public section

namespace ConsensusADMM

universe u v

noncomputable section

/-- The input families and positive factor defining a finite cyclic ADMM configuration. -/
structure CycleConfig (N : ℕ) (E : Type u) [AddCommGroup E] [Module ℝ E] where
  eta : Fin N → E
  nu : Fin N → E
  gamma : ℝ
  two_le : 2 ≤ N
  gamma_pos : 0 < gamma

namespace CycleConfig

/-- Construct a cyclic configuration from its two vector families and positive factor. -/
def ofFamilies {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (eta nu : Fin N → E) (gamma : ℝ) (two_le : 2 ≤ N) (gamma_pos : 0 < gamma) :
    CycleConfig N E :=
  { eta := eta
    nu := nu
    gamma := gamma
    two_le := two_le
    gamma_pos := gamma_pos }

/-- The first family of a configuration constructed by `ofFamilies`. -/
theorem ofFamilies_eta {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (eta nu : Fin N → E) (gamma : ℝ) (two_le : 2 ≤ N) (gamma_pos : 0 < gamma) :
    (ofFamilies eta nu gamma two_le gamma_pos).eta = eta := by
  -- Reduce the first projection of the configuration constructor.
  rfl

/-- The second family of a configuration constructed by `ofFamilies`. -/
theorem ofFamilies_nu {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (eta nu : Fin N → E) (gamma : ℝ) (two_le : 2 ≤ N) (gamma_pos : 0 < gamma) :
    (ofFamilies eta nu gamma two_le gamma_pos).nu = nu := by
  -- Reduce the second projection of the configuration constructor.
  rfl

/-- The factor of a configuration constructed by `ofFamilies`. -/
theorem ofFamilies_gamma {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (eta nu : Fin N → E) (gamma : ℝ) (two_le : 2 ≤ N) (gamma_pos : 0 < gamma) :
    (ofFamilies eta nu gamma two_le gamma_pos).gamma = gamma := by
  -- Reduce the scalar projection of the configuration constructor.
  rfl

/-- The predecessor of a phase index, with indexing taken modulo `N`. -/
def previous {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N,
    Nat.mod_lt _ (lt_of_lt_of_le (Nat.zero_lt_succ 1) q.two_le)⟩

/-- The value of the cyclic predecessor is `(i.val + N - 1) % N`. -/
theorem previous_val {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) :
    (q.previous i).val = (i.val + N - 1) % N := by
  -- Read the value field of the cyclic predecessor.
  rfl

/-- The multiplier residual `ρᵢ = γ⁻¹ • (νᵢ - νᵢ₋₁)`. -/
def residual {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) : E :=
  q.gamma⁻¹ • (q.nu i - q.nu (q.previous i))

/-- Evaluation formula for the multiplier residual. -/
theorem residual_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) :
    q.residual i = q.gamma⁻¹ • (q.nu i - q.nu (q.previous i)) := by
  -- Unfold the residual at the chosen phase.
  rfl

/-- The first projection-cycle vertex `ξᵢ = ηᵢ + ρᵢ`. -/
def xVertex {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) : E :=
  q.eta i + q.residual i

/-- Evaluation formula for the first projection-cycle vertex. -/
theorem xVertex_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) :
    q.xVertex i = q.eta i + q.residual i := by
  -- Unfold the first vertex at the chosen phase.
  rfl

/-- The first supporting normal `aᵢ = ηᵢ₋₁ - νᵢ₋₁ - ξᵢ`. -/
def xNormal {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) : E :=
  q.eta (q.previous i) - q.nu (q.previous i) - q.xVertex i

/-- Evaluation formula for the first supporting normal. -/
theorem xNormal_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) :
    q.xNormal i = q.eta (q.previous i) - q.nu (q.previous i) - q.xVertex i := by
  -- Unfold the first supporting normal at the chosen phase.
  rfl

/-- The second supporting normal `cᵢ = νᵢ₋₁ + ρᵢ`. -/
def yNormal {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) : E :=
  q.nu (q.previous i) + q.residual i

/-- Evaluation formula for the second supporting normal. -/
theorem yNormal_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) :
    q.yNormal i = q.nu (q.previous i) + q.residual i := by
  -- Unfold the second supporting normal at the chosen phase.
  rfl

end CycleConfig

namespace ProjectionCycle

/-- The origin together with the phase vertices indexed by `j ≠ i`.
The value at `i` can also occur at a distinct index. -/
def nonselfVertices {N : ℕ} {E : Type u} [Zero E] (v : Fin N → E) (i : Fin N) : Set E :=
  {0} ∪ {z | ∃ j, j ≠ i ∧ z = v j}

/-- Membership in `nonselfVertices` means being the origin or a distinct phase vertex. -/
theorem mem_nonselfVertices {N : ℕ} {E : Type u} [Zero E] {v : Fin N → E}
    {i : Fin N} {z : E} :
    z ∈ nonselfVertices v i ↔ z = 0 ∨ ∃ j, j ≠ i ∧ z = v j := by
  -- Normalize membership in the union, singleton, and set comprehension.
  simp only [nonselfVertices, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]

end ProjectionCycle

namespace CycleConfig

/-- Transport a cyclic configuration through a real linear map. -/
def map {N : ℕ} {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (q : CycleConfig N E) (L : E →ₗ[ℝ] F) :
    CycleConfig N F :=
  { eta := fun i ↦ L (q.eta i)
    nu := fun i ↦ L (q.nu i)
    gamma := q.gamma
    two_le := q.two_le
    gamma_pos := q.gamma_pos }

/-- Mapping a cyclic configuration preserves the predecessor of every phase. -/
theorem map_previous {N : ℕ} {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (q : CycleConfig N E) (L : E →ₗ[ℝ] F) (i : Fin N) :
    (q.map L).previous i = q.previous i := by
  -- Compare the underlying phase indices; both use the same modular predecessor formula.
  ext
  rfl

/-- A linear map carries the residual family to the residual family of the mapped configuration. -/
theorem map_residual {N : ℕ} {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (q : CycleConfig N E) (L : E →ₗ[ℝ] F) (i : Fin N) :
    (q.map L).residual i = L (q.residual i) := by
  -- Move the linear map through the residual after identifying its predecessor.
  rw [residual_apply, residual_apply, map_previous, LinearMap.map_smul, LinearMap.map_sub]
  rfl

/-- A linear map carries the first vertex family to that of the mapped configuration. -/
theorem map_xVertex {N : ℕ} {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (q : CycleConfig N E) (L : E →ₗ[ℝ] F) (i : Fin N) :
    (q.map L).xVertex i = L (q.xVertex i) := by
  -- Transport the two vertex summands, using naturality of the residual.
  rw [xVertex_apply, xVertex_apply, map_residual, LinearMap.map_add]
  rfl

/-- A linear map carries the first normal family to that of the mapped configuration. -/
theorem map_xNormal {N : ℕ} {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (q : CycleConfig N E) (L : E →ₗ[ℝ] F) (i : Fin N) :
    (q.map L).xNormal i = L (q.xNormal i) := by
  -- Transport the normal's two differences, using naturality of the vertex.
  rw [xNormal_apply, xNormal_apply, map_previous, map_xVertex,
    LinearMap.map_sub, LinearMap.map_sub]
  rfl

/-- A linear map carries the second normal family to that of the mapped configuration. -/
theorem map_yNormal {N : ℕ} {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (q : CycleConfig N E) (L : E →ₗ[ℝ] F) (i : Fin N) :
    (q.map L).yNormal i = L (q.yNormal i) := by
  -- Transport the normal's two summands, using naturality of the residual.
  rw [yNormal_apply, yNormal_apply, map_previous, map_residual, LinearMap.map_add]
  rfl

/-- The four families derived from a cyclic configuration satisfy their defining formulas. -/
theorem cycleData_spec {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (q : CycleConfig N E) (i : Fin N) :
    q.residual i = q.gamma⁻¹ • (q.nu i - q.nu (q.previous i)) ∧
      q.xVertex i = q.eta i + q.residual i ∧
        q.xNormal i = q.eta (q.previous i) - q.nu (q.previous i) - q.xVertex i ∧
          q.yNormal i = q.nu (q.previous i) + q.residual i := by
  -- Assemble the four public evaluation laws without unfolding their definitions again.
  exact ⟨residual_apply q i, xVertex_apply q i, xNormal_apply q i, yNormal_apply q i⟩

end CycleConfig

end

end ConsensusADMM
