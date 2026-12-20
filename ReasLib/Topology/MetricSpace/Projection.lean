/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.ExistsUnique
public import ReasLib.Topology.MetricSpace.BestApproximation

/-!
# Proximinal and Chebyshev sets

A set is proximinal if each ambient point has a best approximation in it,
and Chebyshev if each such approximation is unique. Proximinal sets in
metric spaces are closed, and every nonempty closed subset of a proper
metric space is proximinal.

For a Chebyshev set, the metric projection fixes points of the set. Each
value of the set-valued projector is the singleton containing the unique
nearest point.
-/

@[expose] public section

universe u

variable {X : Type u} [PseudoMetricSpace X]

/-- A set is proximinal when every point of the ambient space has at least one
best approximation in that set. -/
def IsProximinalIn (C : Set X) : Prop :=
  ∀ x : X, ∃ p : X, IsBestApproximation x C p

/-- A set is proximinal exactly when each point admits a best approximation from the set. -/
@[simp] theorem isProximinalIn_iff_forall_exists_bestApproximation (C : Set X) :
    IsProximinalIn C ↔ ∀ x : X, ∃ p : X, IsBestApproximation x C p :=
  Iff.rfl

/-- A set is proximinal exactly when every value of its set-valued projector is nonempty. -/
@[simp] theorem isProximinalIn_iff_forall_setValuedProjector_nonempty (C : Set X) :
    IsProximinalIn C ↔ ∀ x : X, (setValuedProjector C x).Nonempty := by
  simp [IsProximinalIn, Set.Nonempty]

/-- A closure point with a best approximation from `C` coincides with that approximation
and therefore belongs to `C`. -/
private lemma mem_of_mem_closure_of_isBestApproximation {X : Type u} [MetricSpace X]
    {C : Set X} {x p : X} (hx : x ∈ closure C) (hp : IsBestApproximation x C p) : x ∈ C := by
  -- The distance from a closure point to the set is zero.
  have hxp_dist : dist x p = 0 := by
    rw [hp.2, Metric.infDist_zero_of_mem_closure hx]
  have hxp : x = p := dist_eq_zero.mp hxp_dist
  simpa [hxp] using hp.1

/-- The closure of a proximinal set in a metric space is contained in the set. -/
private lemma closure_subset_of_isProximinalIn {X : Type u} [MetricSpace X]
    {C : Set X} (hC : IsProximinalIn C) : closure C ⊆ C := by
  intro x hx
  obtain ⟨p, hp, hbest⟩ := hC x
  exact mem_of_mem_closure_of_isBestApproximation hx ⟨hp, hbest⟩

/-- Every proximinal set in a metric space is closed. -/
theorem IsProximinalIn.isClosed {X : Type u} [MetricSpace X]
    {C : Set X} (hC : IsProximinalIn C) : IsClosed C :=
  (closure_subset_iff_isClosed).mp (closure_subset_of_isProximinalIn hC)

/-- A nonempty subset `C` of a proper metric space is proximinal if and only if it is closed. -/
theorem isProximinalIn_iff_isClosed_of_nonempty {X : Type u} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC : C.Nonempty) : IsProximinalIn C ↔ IsClosed C := by
  constructor
  · exact IsProximinalIn.isClosed
  · intro hclosed
    rw [isProximinalIn_iff_forall_exists_bestApproximation]
    intro x
    -- Properness gives attainment of the distance to a nonempty closed set.
    obtain ⟨p, hpC, hpdist⟩ := hclosed.exists_infDist_eq_dist hC x
    exact ⟨p, hpC, hpdist.symm⟩

/-- A set is Chebyshev when every point of the ambient space has a unique best approximation in
that set. -/
def IsChebyshev (C : Set X) : Prop :=
  ∀ x : X, ∃! p : X, IsBestApproximation x C p

/-- A set is Chebyshev exactly when each point admits a unique best approximation from the set. -/
@[simp] theorem isChebyshev_iff_forall_existsUnique_bestApproximation (C : Set X) :
    IsChebyshev C ↔ ∀ x : X, ∃! p : X, IsBestApproximation x C p :=
  Iff.rfl

/-- A set is Chebyshev exactly when each value of its set-valued projector is a singleton. -/
@[simp] theorem isChebyshev_iff_forall_existsUnique_mem_setValuedProjector (C : Set X) :
    IsChebyshev C ↔ ∀ x : X, ∃! p : X, p ∈ setValuedProjector C x := by
  simp [IsChebyshev]

/-- A Chebyshev set in a pseudometric space is proximinal. For each ambient point,
the unique best approximation supplies the existence required for proximinality. -/
theorem IsChebyshev.isProximinalIn {C : Set X} (hC : IsChebyshev C) : IsProximinalIn C := by
  intro x
  exact ExistsUnique.exists (hC x)

/-- Every Chebyshev set in a metric space is closed. -/
theorem IsChebyshev.isClosed {X : Type u} [MetricSpace X]
    {C : Set X} (hC : IsChebyshev C) : IsClosed C :=
  IsProximinalIn.isClosed (IsChebyshev.isProximinalIn hC)

/-- For a Chebyshev set, the projection point of `x` onto `C` is the unique best approximation in
the ambient space. -/
noncomputable def projectionPoint (C : Set X) (hC : IsChebyshev C) (x : X) : X :=
  (hC x).choose

/-- For a Chebyshev set, the chosen projection point belongs to the set-valued projector. -/
@[simp] theorem projectionPoint_mem_setValuedProjector (C : Set X) (hC : IsChebyshev C) (x : X) :
    projectionPoint C hC x ∈ setValuedProjector C x :=
  (hC x).choose_spec.left

/-- For a Chebyshev set, the chosen projection point is a best approximation. -/
theorem projectionPoint_isBestApproximation (C : Set X) (hC : IsChebyshev C) (x : X) :
    IsBestApproximation x C (projectionPoint C hC x) :=
  projectionPoint_mem_setValuedProjector C hC x

/-- The chosen projection point lies in the Chebyshev set. -/
@[simp] theorem projectionPoint_mem (C : Set X) (hC : IsChebyshev C) (x : X) :
    projectionPoint C hC x ∈ C :=
  (projectionPoint_isBestApproximation C hC x).1

/-- In a Chebyshev set, any best approximation of `x` coincides with the chosen projection point.
-/
theorem eq_projectionPoint_of_isBestApproximation (C : Set X) (hC : IsChebyshev C) {x p : X}
    (hp : IsBestApproximation x C p) : p = projectionPoint C hC x :=
  (hC x).unique hp (projectionPoint_isBestApproximation C hC x)

/-- Every member of a Chebyshev set is fixed by its projection, since it realizes distance zero
to the set. -/
theorem IsChebyshev.projectionPoint_eq_self_of_mem {C : Set X} (hC : IsChebyshev C)
    {x : X} (hx : x ∈ C) : projectionPoint C hC x = x := by
  have hbest : IsBestApproximation x C x := ⟨hx, (dist_self x).trans
    (Metric.infDist_zero_of_mem hx).symm⟩
  exact (eq_projectionPoint_of_isBestApproximation C hC hbest).symm

/-- In a Chebyshev set `C`, every member distinct from the projection of `x` onto `C`
is strictly farther from `x` than the projection is. -/
theorem IsChebyshev.dist_projectionPoint_lt_dist_of_mem_ne {C : Set X} (hC : IsChebyshev C) {x y : X}
    (hy : y ∈ C) (hy_ne : y ≠ projectionPoint C hC x) :
    dist x (projectionPoint C hC x) < dist x y := by
  -- The projection realizes the infimum distance, so it is never farther than another point of `C`.
  have hle : dist x (projectionPoint C hC x) ≤ dist x y := by
    calc
      dist x (projectionPoint C hC x) = Metric.infDist x C := by
        exact (projectionPoint_isBestApproximation C hC x).2
      _ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  -- Equality would make `y` another best approximation, contradicting uniqueness.
  refine lt_of_le_of_ne hle ?_
  intro hdist_eq
  have hy_best : IsBestApproximation x C y := by
    refine ⟨hy, ?_⟩
    calc
      dist x y = dist x (projectionPoint C hC x) := hdist_eq.symm
      _ = Metric.infDist x C := by
        exact (projectionPoint_isBestApproximation C hC x).2
  have hy_proj : y = projectionPoint C hC x :=
    eq_projectionPoint_of_isBestApproximation C hC hy_best
  exact hy_ne hy_proj

/-- For a Chebyshev set, each value of the set-valued projector is the singleton consisting of the
chosen projection point. -/
@[simp] theorem setValuedProjector_eq_singleton_projectionPoint
    (C : Set X) (hC : IsChebyshev C) (x : X) :
    setValuedProjector C x = ({projectionPoint C hC x} : Set X) := by
  ext p
  constructor
  · intro hp
    rw [Set.mem_singleton_iff]
    exact eq_projectionPoint_of_isBestApproximation C hC <|
      mem_setValuedProjector_iff.mp hp
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    rw [hp]
    exact projectionPoint_mem_setValuedProjector C hC x

/-- For a Chebyshev set, the projector is the single-valued specialization of the set-valued
projector, with codomain restricted to `C`. -/
noncomputable def chebyshevProjector (C : Set X) (hC : IsChebyshev C) : X → C :=
  fun x ↦ ⟨projectionPoint C hC x, projectionPoint_mem C hC x⟩

/-- The Chebyshev projector returns a best approximation to the original point. -/
theorem chebyshevProjector_isBestApproximation (C : Set X) (hC : IsChebyshev C) (x : X) :
    IsBestApproximation x C (chebyshevProjector C hC x : X) :=
  projectionPoint_isBestApproximation C hC x
