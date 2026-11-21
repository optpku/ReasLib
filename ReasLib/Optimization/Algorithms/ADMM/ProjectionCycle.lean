module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM

universe u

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
  ν ((k : ZMod N) - 1)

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

end ConsensusADMM
