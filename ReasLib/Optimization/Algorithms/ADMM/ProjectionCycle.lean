/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Support conditions for consensus ADMM projection cycles

Two cyclic families indexed by `ZMod N` give the second-block vertices and
multipliers. Scaled multiplier differences give the residuals, which determine
the first-block vertices and the two support normals. The module forms the
two convex hulls by adjoining the origin and defines the associated sequences.

The projection-cycle predicates test the normals against the origin and
vertices at other phases, with strict inequalities in the strict variant.
A common orthogonal phase shift reduces the strict tests to phase zero.
In scaled multiplier coordinates the residual stays fixed as the relaxation
factor varies, and the support pairings are affine in that factor.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM

universe u v

noncomputable section

namespace ProjectionCycle

/-- The multiplier residual `ρᵢ = γ⁻¹ • (νᵢ - νᵢ₋₁)` of cyclic data. -/
def residual {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (ν : ZMod N → E) (i : ZMod N) : E :=
  γ⁻¹ • (ν i - ν (i - 1))

/-- Evaluation formula for the multiplier residual. -/
theorem residual_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (ν : ZMod N → E) (i : ZMod N) :
    residual γ ν i = γ⁻¹ • (ν i - ν (i - 1)) := by
  rfl

/-- The first projection-cycle vertex `ξᵢ = ηᵢ + ρᵢ`. -/
def xVertex {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (i : ZMod N) : E :=
  η i + residual γ ν i

/-- Evaluation formula for the first projection-cycle vertex. -/
theorem xVertex_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (i : ZMod N) :
    xVertex γ η ν i = η i + residual γ ν i := by
  rfl

/-- The first supporting normal `aᵢ = ηᵢ₋₁ - νᵢ₋₁ - ξᵢ`. -/
def firstNormal {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (i : ZMod N) : E :=
  η (i - 1) - ν (i - 1) - xVertex γ η ν i

/-- Evaluation formula for the first supporting normal. -/
theorem firstNormal_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (i : ZMod N) :
    firstNormal γ η ν i = η (i - 1) - ν (i - 1) - xVertex γ η ν i := by
  -- Expose the defining expression for the first supporting normal.
  rfl

/-- The second supporting normal `cᵢ = νᵢ₋₁ + ρᵢ`. -/
def secondNormal {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (ν : ZMod N → E) (i : ZMod N) : E :=
  ν (i - 1) + residual γ ν i

/-- Evaluation formula for the second supporting normal. -/
theorem secondNormal_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (ν : ZMod N → E) (i : ZMod N) :
    secondNormal γ ν i = ν (i - 1) + residual γ ν i := by
  -- Expose the defining expression for the second supporting normal.
  rfl

/-- The four derived cycle vectors commute with a real linear map applied to the input families. -/
theorem cycleVectors_map {N : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗ[ℝ] F) (γ : ℝ) (η ν : ZMod N → E) (i : ZMod N) :
    residual γ (fun j ↦ L (ν j)) i = L (residual γ ν i) ∧
    xVertex γ (fun j ↦ L (η j)) (fun j ↦ L (ν j)) i = L (xVertex γ η ν i) ∧
    firstNormal γ (fun j ↦ L (η j)) (fun j ↦ L (ν j)) i = L (firstNormal γ η ν i) ∧
    secondNormal γ (fun j ↦ L (ν j)) i = L (secondNormal γ ν i) := by
  simp [residual_apply, xVertex_apply, firstNormal_apply, secondNormal_apply]

/-- The origin and every phase vertex other than `p i` are supported at `p i`
by the normal `n i`. -/
def NonselfSupports {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p n : ZMod N → E) : Prop :=
  ∀ i, 0 ≤ inner ℝ (n i) (p i) ∧
    ∀ j, j ≠ i → 0 ≤ inner ℝ (n i) (p i - p j)

/-- Nonself support is support against the origin and every distinct phase vertex. -/
theorem nonselfSupports_iff {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p n : ZMod N → E} :
    NonselfSupports p n ↔
      ∀ i, 0 ≤ inner ℝ (n i) (p i) ∧
        ∀ j, j ≠ i → 0 ≤ inner ℝ (n i) (p i - p j) := by
  -- Unfold the support predicate to its origin and nonself inequalities.
  rfl

/-- Strict support against the origin and every phase vertex other than `p i`. -/
def StrictNonselfSupports {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p n : ZMod N → E) : Prop :=
  ∀ i, 0 < inner ℝ (n i) (p i) ∧
    ∀ j, j ≠ i → 0 < inner ℝ (n i) (p i - p j)

/-- Strict nonself support is exactly strict support against zero and each distinct phase. -/
theorem strictNonselfSupports_iff {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p n : ZMod N → E} :
    StrictNonselfSupports p n ↔
      ∀ i, 0 < inner ℝ (n i) (p i) ∧
        ∀ j, j ≠ i → 0 < inner ℝ (n i) (p i - p j) := by
  -- Expose the origin and distinct-phase inequalities in the definition.
  rfl

/-- A real linear isometry preserves and reflects strict support against the origin
and each distinct phase. -/
theorem strictNonselfSupports_map_iff {N : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (p n : ZMod N → E) :
    StrictNonselfSupports (fun i ↦ L (p i)) (fun i ↦ L (n i)) ↔
      StrictNonselfSupports p n := by
  simp only [strictNonselfSupports_iff, ← map_sub, LinearIsometry.inner_map_map]

/-- An injective family of nonzero vectors of equal norm strictly supports the origin
and every other phase at each vertex, using the vertex itself as normal. -/
theorem strictNonselfSupports_self {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ZMod N → E}
    (hinj : Function.Injective p) (hnonzero : ∀ i, p i ≠ 0)
    (hnorm : ∀ i j, ‖p i‖ = ‖p j‖) : StrictNonselfSupports p p := by
  intro i
  refine ⟨real_inner_self_pos.mpr (hnonzero i), fun j hji ↦ ?_⟩
  have hd : p i - p j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hji (hinj h).symm)
  have hdist := real_inner_self_pos.mpr hd
  have hnormsq : inner ℝ (p i) (p i) = inner ℝ (p j) (p j) := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm i j]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (p j) (p i)] at hdist ⊢
  linarith

/-- A function on a nonzero cyclic index with arbitrary codomain is constant
if it is invariant under adding one. -/
theorem cyclic_statistic_constant {N : ℕ} [NeZero N] {α : Type*} (f : ZMod N → α)
    (hstep : ∀ i, f (i + 1) = f i) : ∀ i j, f i = f j := by
  have hnat : ∀ k : ℕ, f (k : ZMod N) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k hk => simpa [Nat.cast_add, Nat.cast_one] using (hstep (k : ZMod N)).trans hk
  intro i j
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective i
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective j
  exact (hnat a).trans (hnat b).symm

/-- Orthogonal cyclic symmetry advances both cycle families by one phase. -/
def HasOrthogonalCyclicSymmetry {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (η ν : ZMod N → E) : Prop :=
  ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (η i) = η (i + 1) ∧ U (ν i) = ν (i + 1)

/-- Orthogonal cyclic symmetry is witnessed by one isometry advancing both families. -/
theorem hasOrthogonalCyclicSymmetry_iff {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {η ν : ZMod N → E} :
    HasOrthogonalCyclicSymmetry η ν ↔
      ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (η i) = η (i + 1) ∧ U (ν i) = ν (i + 1) := by
  -- Expose the isometry witnessing cyclic symmetry.
  rfl

/-- The convex hull of the origin and the first-block cycle vertices. -/
def xSet {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) : Set E :=
  convexHull ℝ (Set.insert 0 (Set.range (xVertex γ η ν)))

/-- The first cycle set is the convex hull of the origin and the `xVertex` range. -/
theorem xSet_def {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) :
    xSet γ η ν = convexHull ℝ (Set.insert 0 (Set.range (xVertex γ η ν))) := by
  -- Expose the convex-hull definition of the first cycle set.
  rfl

/-- The convex hull of the origin and the second-block cycle vertices. -/
def ySet {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (η : ZMod N → E) : Set E :=
  convexHull ℝ (Set.insert 0 (Set.range η))

/-- The second cycle set is the convex hull of the origin and the `η` range. -/
theorem ySet_def {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (η : ZMod N → E) :
    ySet η = convexHull ℝ (Set.insert 0 (Set.range η)) := by
  -- Expose the convex-hull definition of the second cycle set.
  rfl

/-- The prescribed first-block sequence, shifted so update `k + 1` has phase `k`. -/
def xSequence {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (k : ℕ) : E :=
  xVertex γ η ν ((k : ZMod N) - 1)

/-- Evaluation of the prescribed first-block sequence. -/
theorem xSequence_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (k : ℕ) :
    xSequence γ η ν k = xVertex γ η ν ((k : ZMod N) - 1) := by
  -- Evaluate the prescribed first-block sequence at its shifted phase.
  rfl

/-- The first-block value after update `k` is the phase-`k` vertex. -/
theorem xSequence_succ {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (k : ℕ) :
    xSequence γ η ν (k + 1) = xVertex γ η ν (k : ZMod N) := by
  -- The successor cast contributes one, which cancels the phase shift.
  simp only [xSequence_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- The prescribed second-block sequence, initialized at the predecessor phase. -/
def ySequence {N : ℕ} {E : Type u} (η : ZMod N → E) (k : ℕ) : E :=
  η ((k : ZMod N) - 1)

/-- Evaluation of the prescribed second-block sequence. -/
theorem ySequence_apply {N : ℕ} {E : Type u} (η : ZMod N → E) (k : ℕ) :
    ySequence η k = η ((k : ZMod N) - 1) := by
  -- Evaluate the prescribed second-block sequence at its shifted phase.
  rfl

/-- The second-block sequence starts at the predecessor of phase zero. -/
theorem ySequence_zero {N : ℕ} {E : Type u} (η : ZMod N → E) :
    ySequence η 0 = η (-1) := by
  -- At time zero, the shifted phase is the predecessor of zero.
  simp only [ySequence_apply, Nat.cast_zero, zero_sub]

/-- The second-block value after update `k` is the phase-`k` vertex. -/
theorem ySequence_succ {N : ℕ} {E : Type u} (η : ZMod N → E) (k : ℕ) :
    ySequence η (k + 1) = η (k : ZMod N) := by
  -- The successor cast contributes one, which cancels the phase shift.
  simp only [ySequence_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- The prescribed multiplier sequence, initialized at the predecessor phase. -/
def dualSequence {N : ℕ} {E : Type u} (ν : ZMod N → E) (k : ℕ) : E :=
  _root_.ConsensusADMM.ProjectionCycle.ySequence ν k

/-- Evaluation of the prescribed multiplier sequence. -/
theorem dualSequence_apply {N : ℕ} {E : Type u} (ν : ZMod N → E) (k : ℕ) :
    dualSequence ν k = ν ((k : ZMod N) - 1) := by
  -- Evaluate the prescribed multiplier sequence at its shifted phase.
  rfl

/-- The multiplier sequence starts at the predecessor phase of zero. -/
theorem dualSequence_zero {N : ℕ} {E : Type u} (ν : ZMod N → E) :
    dualSequence ν 0 = ν (-1) := by
  -- At time zero, the shifted multiplier phase is the predecessor of zero.
  simp only [dualSequence_apply, Nat.cast_zero, zero_sub]

/-- The multiplier after update `k` is the phase-`k` value. -/
theorem dualSequence_succ {N : ℕ} {E : Type u} (ν : ZMod N → E) (k : ℕ) :
    dualSequence ν (k + 1) = ν (k : ZMod N) := by
  -- The successor cast contributes one, which cancels the multiplier phase shift.
  simp only [dualSequence_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- The primal residual sequence of the prescribed post-update trajectory. -/
def primalResidual {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (k : ℕ) : E :=
  xSequence γ η ν (k + 1) - ySequence η (k + 1)

/-- The primal residual at time `k` is the configured residual at phase `k`. -/
theorem primalResidual_apply {N : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) (k : ℕ) :
    primalResidual γ η ν k = residual γ ν (k : ZMod N) := by
  -- Normalize both post-update sequences to phase `k`, then cancel the common vertex.
  simp only [primalResidual, xSequence_succ, ySequence_succ, xVertex_apply,
    add_sub_cancel_left]

end ProjectionCycle

/-- The two nonself-support families defining a projection cycle. -/
def IsProjectionCycle {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) : Prop :=
  ProjectionCycle.NonselfSupports (ProjectionCycle.xVertex γ η ν)
      (ProjectionCycle.firstNormal γ η ν) ∧
    ProjectionCycle.NonselfSupports η (ProjectionCycle.secondNormal γ ν)

/-- A projection cycle is exactly the pair of first- and second-block support families. -/
theorem isProjectionCycle_iff {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ} {η ν : ZMod N → E} :
    IsProjectionCycle γ η ν ↔
      ProjectionCycle.NonselfSupports (ProjectionCycle.xVertex γ η ν)
          (ProjectionCycle.firstNormal γ η ν) ∧
        ProjectionCycle.NonselfSupports η (ProjectionCycle.secondNormal γ ν) := by
  -- Expose the two support families bundled by the projection-cycle predicate.
  rfl

/-- At least one of the two projection-cycle blocks has all nonself supports strict. -/
def HasStrictBlock {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) : Prop :=
  ProjectionCycle.StrictNonselfSupports (ProjectionCycle.xVertex γ η ν)
      (ProjectionCycle.firstNormal γ η ν) ∨
    ProjectionCycle.StrictNonselfSupports η (ProjectionCycle.secondNormal γ ν)

/-- Having a strict block is the disjunction of strict first- and second-block support. -/
theorem hasStrictBlock_iff {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ} {η ν : ZMod N → E} :
    HasStrictBlock γ η ν ↔
      ProjectionCycle.StrictNonselfSupports (ProjectionCycle.xVertex γ η ν)
          (ProjectionCycle.firstNormal γ η ν) ∨
        ProjectionCycle.StrictNonselfSupports η (ProjectionCycle.secondNormal γ ν) := by
  -- Expose the choice of a strict support block.
  rfl

/-- A strict projection cycle has strict nonself supports in both blocks. -/
def IsStrictProjectionCycle {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (η ν : ZMod N → E) : Prop :=
  ProjectionCycle.StrictNonselfSupports (ProjectionCycle.xVertex γ η ν)
      (ProjectionCycle.firstNormal γ η ν) ∧
    ProjectionCycle.StrictNonselfSupports η (ProjectionCycle.secondNormal γ ν)

/-- A strict projection cycle is exactly the pair of strict support families. -/
theorem isStrictProjectionCycle_iff {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ} {η ν : ZMod N → E} :
    IsStrictProjectionCycle γ η ν ↔
      ProjectionCycle.StrictNonselfSupports (ProjectionCycle.xVertex γ η ν)
          (ProjectionCycle.firstNormal γ η ν) ∧
        ProjectionCycle.StrictNonselfSupports η (ProjectionCycle.secondNormal γ ν) := by
  -- Expose the two strict support families.
  rfl

namespace IsStrictProjectionCycle

open ProjectionCycle in
/-- Real linear isometries preserve and reflect strict projection cycles. -/
theorem map_iff {N : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (γ : ℝ) (η ν : ZMod N → E) :
    IsStrictProjectionCycle γ (fun i ↦ L (η i)) (fun i ↦ L (ν i)) ↔
      IsStrictProjectionCycle γ η ν := by
  have hx : xVertex γ (fun i ↦ L (η i)) (fun i ↦ L (ν i)) =
      fun i ↦ L (xVertex γ η ν i) :=
    funext fun i ↦ (cycleVectors_map L.toLinearMap γ η ν i).2.1
  have ha : firstNormal γ (fun i ↦ L (η i)) (fun i ↦ L (ν i)) =
      fun i ↦ L (firstNormal γ η ν i) :=
    funext fun i ↦ (cycleVectors_map L.toLinearMap γ η ν i).2.2.1
  have hc : secondNormal γ (fun i ↦ L (ν i)) = fun i ↦ L (secondNormal γ ν i) :=
    funext fun i ↦ (cycleVectors_map L.toLinearMap γ η ν i).2.2.2
  simpa only [isStrictProjectionCycle_iff, hx, ha, hc] using
    and_congr
      (strictNonselfSupports_map_iff L (xVertex γ η ν) (firstNormal γ η ν))
      (strictNonselfSupports_map_iff L η (secondNormal γ ν))

/-- Forgetting strictness turns a strict projection cycle into a projection cycle. -/
theorem isProjectionCycle {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ} {η ν : ZMod N → E}
    (hcycle : IsStrictProjectionCycle γ η ν) : IsProjectionCycle γ η ν := by
  -- Each strict support inequality implies the corresponding non-strict one.
  rcases isStrictProjectionCycle_iff.mp hcycle with ⟨hfirst, hsecond⟩
  apply isProjectionCycle_iff.mpr
  constructor
  · show ProjectionCycle.NonselfSupports (ProjectionCycle.xVertex γ η ν)
      (ProjectionCycle.firstNormal γ η ν)
    intro i
    exact ⟨(hfirst i).1.le, fun j hj ↦ ((hfirst i).2 j hj).le⟩
  · show ProjectionCycle.NonselfSupports η (ProjectionCycle.secondNormal γ ν)
    intro i
    exact ⟨(hsecond i).1.le, fun j hj ↦ ((hsecond i).2 j hj).le⟩

end IsStrictProjectionCycle

end

/-- A common orthogonal phase shift makes the paired inner product of two
advanced cyclic families independent of the phase. -/
lemma cyclicInner_eq_zeroPhase
    {N : ℕ} [NeZero N] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : ZMod N → E) (U : E ≃ₗᵢ[ℝ] E)
    (advance : ∀ i, U (p i) = p (i + 1) ∧ U (n i) = n (i + 1))
    (i : ZMod N) :
    inner ℝ (n i) (p i) = inner ℝ (n 0) (p 0) := by
  -- The common isometry makes the paired inner product successor-invariant.
  have next_eq (j : ZMod N) :
      inner ℝ (n (j + 1)) (p (j + 1)) = inner ℝ (n j) (p j) := by
    rw [← (advance j).2, ← (advance j).1,
      LinearIsometryEquiv.inner_map_map]
  exact ProjectionCycle.cyclic_statistic_constant (fun j ↦ inner ℝ (n j) (p j)) next_eq i 0

/-- Strict cyclic supports with an orthogonal phase shift have one positive
self-product, and each phase form is strictly active at its own vertex. -/
lemma cyclicSupport_activeForm
    {N : ℕ} [NeZero N] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : ZMod N → E)
    (supports : ProjectionCycle.StrictNonselfSupports p n)
    (symmetry : ProjectionCycle.HasOrthogonalCyclicSymmetry p n) :
    ∃ α : ℝ, 0 < α ∧
      (∀ i, inner ℝ (n i) (p i) = α) ∧
      ∀ i j, j ≠ i → inner ℝ (n j) (p i) < α := by
  -- Choose the zero-phase value and use cyclic invariance for every self term.
  obtain ⟨U, advance⟩ := symmetry
  let α := inner ℝ (n 0) (p 0)
  have alpha_pos : 0 < α := (supports 0).1
  have self_eq (i : ZMod N) : inner ℝ (n i) (p i) = α := by
    exact cyclicInner_eq_zeroPhase p n U advance i
  refine ⟨α, alpha_pos, self_eq, ?_⟩
  -- The strict support inequality for normal `n j`, rewritten with the common
  -- self-product, says precisely that its value at `p i` is smaller.
  intro i j hji
  have strict_support := (supports j).2 i hji.symm
  rw [inner_sub_right, self_eq j] at strict_support
  linarith

/-- Orthogonal symmetry of projection-cycle data advances the two derived
vertex-normal support families as well. -/
lemma projectionCycleSupportFamilies_hasOrthogonalCyclicSymmetry
    {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gamma : ℝ) (eta nu : ZMod N → E)
    (symmetry : ProjectionCycle.HasOrthogonalCyclicSymmetry eta nu) :
    ProjectionCycle.HasOrthogonalCyclicSymmetry
        (ProjectionCycle.xVertex gamma eta nu)
        (ProjectionCycle.firstNormal gamma eta nu) ∧
      ProjectionCycle.HasOrthogonalCyclicSymmetry eta
        (ProjectionCycle.secondNormal gamma nu) := by
  obtain ⟨U, advance⟩ := symmetry
  -- Linearity transports the residual recurrence through the phase isometry.
  have residual_advance (i : ZMod N) :
      U (ProjectionCycle.residual gamma nu i) =
        ProjectionCycle.residual gamma nu (i + 1) := by
    rw [ProjectionCycle.residual_apply, ProjectionCycle.residual_apply,
      LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_sub,
      (advance i).2, (advance (i - 1)).2]
    simp only [sub_add_cancel, add_sub_cancel_right]
  have vertex_advance (i : ZMod N) :
      U (ProjectionCycle.xVertex gamma eta nu i) =
        ProjectionCycle.xVertex gamma eta nu (i + 1) := by
    rw [ProjectionCycle.xVertex_apply, ProjectionCycle.xVertex_apply,
      LinearIsometryEquiv.map_add, (advance i).1, residual_advance]
  have firstNormal_advance (i : ZMod N) :
      U (ProjectionCycle.firstNormal gamma eta nu i) =
        ProjectionCycle.firstNormal gamma eta nu (i + 1) := by
    rw [ProjectionCycle.firstNormal_apply, ProjectionCycle.firstNormal_apply,
      LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_sub,
      (advance (i - 1)).1, (advance (i - 1)).2, vertex_advance]
    simp only [sub_add_cancel, add_sub_cancel_right]
  have secondNormal_advance (i : ZMod N) :
      U (ProjectionCycle.secondNormal gamma nu i) =
        ProjectionCycle.secondNormal gamma nu (i + 1) := by
    rw [ProjectionCycle.secondNormal_apply, ProjectionCycle.secondNormal_apply,
      LinearIsometryEquiv.map_add, (advance (i - 1)).2, residual_advance]
    simp only [sub_add_cancel, add_sub_cancel_right]
  -- Package the same isometry with its two derived phase-advance laws.
  exact ⟨⟨U, fun i ↦ ⟨vertex_advance i, firstNormal_advance i⟩⟩,
    ⟨U, fun i ↦ ⟨(advance i).1, secondNormal_advance i⟩⟩⟩

/-- Strict support at phase zero tests the origin and every vertex at a
nonzero cyclic displacement against the phase-zero normal. -/
def ZeroPhaseStrictSupports {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p n : ZMod N → E) : Prop :=
  0 < inner ℝ (n 0) (p 0) ∧
    ∀ j, j ≠ 0 → 0 < inner ℝ (n 0) (p 0 - p j)

namespace ProjectionCycle

/-- An orthogonal phase shift preserves a support product at any fixed
cyclic displacement, including displacements crossing phase zero. -/
theorem inner_displacement_eq_zeroPhase {N : ℕ} [NeZero N] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p n : ZMod N → E)
    (symmetry : HasOrthogonalCyclicSymmetry p n)
    (i j : ZMod N) :
    inner ℝ (n i) (p i - p (i + j)) =
      inner ℝ (n 0) (p 0 - p j) := by
  obtain ⟨U, advance⟩ := symmetry
  let f : ZMod N → ℝ := fun k ↦ inner ℝ (n k) (p k - p (k + j))
  have hstep (k : ZMod N) : f (k + 1) = f k := by
    dsimp only [f]
    rw [← (advance k).2, ← (advance k).1,
      add_right_comm k 1 j,
      ← (advance (k + j)).1, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.inner_map_map]
  simpa only [f, zero_add] using
    cyclic_statistic_constant f hstep i 0

/-- Under orthogonal cyclic symmetry, `N` strict phase-zero comparisons
are equivalent to all `N²` strict nonself support comparisons. -/
theorem strictNonselfSupports_iff_atZero {N : ℕ} [NeZero N] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p n : ZMod N → E)
    (symmetry : HasOrthogonalCyclicSymmetry p n) :
    StrictNonselfSupports p n ↔ ZeroPhaseStrictSupports p n := by
  constructor
  · intro supports
    exact supports 0
  · intro supports i
    obtain ⟨U, advance⟩ := symmetry
    refine ⟨?_, fun j hji ↦ ?_⟩
    · rw [cyclicInner_eq_zeroPhase p n U advance i]
      exact supports.1
    · have hdiff : j - i ≠ 0 := sub_ne_zero.mpr hji
      have h := inner_displacement_eq_zeroPhase p n ⟨U, advance⟩ i (j - i)
      rw [show i + (j - i) = j by rw [add_comm i, sub_add_cancel]] at h
      rw [h]
      exact supports.2 (j - i) hdiff

/-- Both derived vertex-normal pairs inherit the common orthogonal phase
shift, so the two phase-zero support lists certify a strict projection cycle. -/
theorem isStrictProjectionCycle_of_supportsAtZero {N : ℕ} [NeZero N] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γ : ℝ) (η ν : ZMod N → E)
    (symmetry : HasOrthogonalCyclicSymmetry η ν)
    (hfirst : ZeroPhaseStrictSupports (xVertex γ η ν)
      (firstNormal γ η ν))
    (hsecond : ZeroPhaseStrictSupports η (secondNormal γ ν)) :
    IsStrictProjectionCycle γ η ν := by
  obtain ⟨hsymFirst, hsymSecond⟩ :=
    projectionCycleSupportFamilies_hasOrthogonalCyclicSymmetry γ η ν symmetry
  exact isStrictProjectionCycle_iff.mpr
    ⟨(strictNonselfSupports_iff_atZero _ _ hsymFirst).2 hfirst,
      (strictNonselfSupports_iff_atZero _ _ hsymSecond).2 hsecond⟩

end ProjectionCycle

namespace RefinedEndpoint

variable {N : ℕ} {E : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fixing the scaled multiplier vertices fixes the primal residuals,
independently of the multiplier factor. -/
def displacement (w : ZMod N → E) (i : ZMod N) : E := w i - w (i - 1)

/-- The first-block vertex at phase `i` is the second-block vertex plus the fixed
multiplier displacement at that phase. -/
def imageVertex (η w : ZMod N → E) (i : ZMod N) : E := η i + displacement w i

/-- The first normal is affine in the factor with the primal vertices fixed. -/
def firstSupportNormal (γ : ℝ) (η w : ZMod N → E) (i : ZMod N) : E :=
  η (i - 1) - imageVertex η w i - γ • w (i - 1)

/-- The second normal is affine in the factor with the primal vertices fixed. -/
def secondSupportNormal (γ : ℝ) (w : ZMod N → E) (i : ZMod N) : E :=
  displacement w i + γ • w (i - 1)

end RefinedEndpoint

namespace ProjectionCycle

open RefinedEndpoint

variable {N : ℕ} {E : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaling every multiplier vertex by a nonzero factor cancels the
inverse factor in the projection-cycle residual. -/
theorem residual_scaled (γ : ℝ) (hγ : γ ≠ 0) (w : ZMod N → E) (i : ZMod N) :
    residual γ (fun k ↦ γ • w k) i = displacement w i := by
  rw [residual_apply, ← smul_sub, smul_smul,
    inv_mul_cancel₀ hγ, one_smul]
  rfl

/-- With multiplier vertices scaled by a nonzero factor, the first-block vertices
are the fixed-data vertices and are independent of that factor. -/
theorem xVertex_scaled (γ : ℝ) (hγ : γ ≠ 0) (η w : ZMod N → E) (i : ZMod N) :
    xVertex γ η (fun k ↦ γ • w k) i = imageVertex η w i := by
  rw [xVertex_apply, residual_scaled γ hγ]
  rfl

/-- For a nonzero factor, the first support normal in fixed multiplier coordinates
agrees with the projection-cycle normal for the scaled multiplier vertices. -/
theorem firstNormal_scaled (γ : ℝ) (hγ : γ ≠ 0) (η w : ZMod N → E)
    (i : ZMod N) :
    firstNormal γ η (fun k ↦ γ • w k) i =
      firstSupportNormal γ η w i := by
  rw [firstNormal_apply, xVertex_scaled γ hγ]
  dsimp only [firstSupportNormal]
  abel

/-- For a nonzero factor, the second support normal in fixed multiplier coordinates
agrees with the projection-cycle normal for the scaled multiplier vertices. -/
theorem secondNormal_scaled (γ : ℝ) (hγ : γ ≠ 0) (w : ZMod N → E)
    (i : ZMod N) :
    secondNormal γ (fun k ↦ γ • w k) i =
      secondSupportNormal γ w i := by
  rw [secondNormal_apply, residual_scaled γ hγ]
  dsimp only [secondSupportNormal]
  abel

/-- The inner product of the first support normal with a fixed test vector is
affine in the multiplier factor, with slope given by the negative inner product
of the preceding multiplier vertex with that vector. -/
theorem firstSupportInner_affine (γ : ℝ) (η w : ZMod N → E)
    (i : ZMod N) (z : E) :
    inner ℝ (firstSupportNormal γ η w i) z =
      inner ℝ (η (i - 1) - imageVertex η w i) z -
        γ * inner ℝ (w (i - 1)) z := by
  simp only [firstSupportNormal, inner_sub_left, real_inner_smul_left]

/-- The inner product of the second support normal with a fixed test vector is
affine in the multiplier factor, with slope given by the inner product of the
preceding multiplier vertex with that vector. -/
theorem secondSupportInner_affine (γ : ℝ) (w : ZMod N → E)
    (i : ZMod N) (z : E) :
    inner ℝ (secondSupportNormal γ w i) z =
      inner ℝ (displacement w i) z + γ * inner ℝ (w (i - 1)) z := by
  simp only [secondSupportNormal, inner_add_left, real_inner_smul_left]

/-- The same orthogonal phase shift advances both the unchanged first family and
any real scalar multiple of the second family. -/
theorem HasOrthogonalCyclicSymmetry.smul_right (γ : ℝ) (η w : ZMod N → E)
    (symmetry : HasOrthogonalCyclicSymmetry η w) :
    HasOrthogonalCyclicSymmetry η (fun k ↦ γ • w k) := by
  obtain ⟨U, advance⟩ := symmetry
  refine ⟨U, fun i ↦ ⟨(advance i).1, ?_⟩⟩
  rw [U.map_smul, (advance i).2]

end ProjectionCycle

end ConsensusADMM
