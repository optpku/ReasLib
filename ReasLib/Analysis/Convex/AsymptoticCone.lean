/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Affine.AsymptoticCone

/-!
# Affine rays and asymptotic cones

An affine ray with nonzero direction yields a nonzero element of the
asymptotic cone of any set containing the ray. For closed convex sets,
the converse holds. In a finite-dimensional real normed space, a
closed convex set is therefore bounded exactly when it contains no
affine ray with nonzero direction.
-/

@[expose] public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset of a real vector space contains a ray when it contains every nonnegative point
on an affine ray with nonzero direction. -/
def ContainsRay (S : Set E) : Prop :=
  ∃ x d : E, d ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → x + t • d ∈ S

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonnegative affine ray in a set determines its direction in the asymptotic cone. -/
lemma mem_asymptoticCone_of_forall_nonneg_add_smul_mem
    {S : Set E} {x d : E}
    (h : ∀ t : ℝ, 0 ≤ t → x + t • d ∈ S) :
    d ∈ (asymptoticCone ℝ S : Set E) := by
  rw [mem_asymptoticCone_iff]
  have hTendstoBase :
      Filter.Tendsto (fun t : ℝ ↦ t • d) Filter.atTop
        ((AffineSpace.asymptoticNhds ℝ E d : Filter E)) := by
    simpa using Filter.tendsto_id.atTop_smul_const_tendsto_asymptoticNhds d
  have hTendsto :
      Filter.Tendsto (fun t : ℝ ↦ t • d + x) Filter.atTop
        ((AffineSpace.asymptoticNhds ℝ E d : Filter E)) := by
    simpa [vadd_eq_add] using hTendstoBase.asymptoticNhds_vadd_const x
  have hEventually : ∀ᶠ t : ℝ in Filter.atTop, t • d + x ∈ S := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [add_comm] using h t ht
  exact hTendsto.frequently (Filter.Eventually.frequently hEventually)

/-- A nonzero asymptotic direction of a closed convex set generates an affine ray in that set. -/
lemma containsRay_of_ne_zero_mem_asymptoticCone
    {S : Set E} (hS_closed : IsClosed S) (hS_convex : Convex ℝ S)
    {d : E} (hd0 : d ≠ 0) (hd : d ∈ (asymptoticCone ℝ S : Set E)) :
    ContainsRay S := by
  rcases asymptoticCone_nonempty.mp ⟨d, hd⟩ with ⟨x, hx⟩
  refine ⟨x, d, hd0, ?_⟩
  intro t ht
  simpa [vadd_eq_add, add_comm] using
    hS_convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hS_closed ht hd hx

/-- For a closed convex set, affine-ray containment is equivalent to a nonzero asymptotic direction. -/
lemma containsRay_iff_exists_ne_zero_mem_asymptoticCone
    {S : Set E} (hS_closed : IsClosed S) (hS_convex : Convex ℝ S) :
    ContainsRay S ↔ ∃ d : E, d ≠ 0 ∧ d ∈ (asymptoticCone ℝ S : Set E) := by
  constructor
  · rintro ⟨x, d, hd0, hxd⟩
    exact ⟨d, hd0, mem_asymptoticCone_of_forall_nonneg_add_smul_mem hxd⟩
  · rintro ⟨d, hd0, hd⟩
    exact containsRay_of_ne_zero_mem_asymptoticCone hS_closed hS_convex hd0 hd

variable [FiniteDimensional ℝ E]

/-- A closed convex set in finite-dimensional real normed space is bounded exactly when it
contains no affine ray. -/
theorem closed_convex_isBounded_iff_not_containsRay
    {S : Set E} (hS_closed : IsClosed S) (hS_convex : Convex ℝ S) :
    Bornology.IsBounded S ↔ ¬ ContainsRay S := by
  constructor
  · intro hBounded hRay
    rcases (containsRay_iff_exists_ne_zero_mem_asymptoticCone hS_closed hS_convex).mp hRay with
      ⟨d, hd0, hd⟩
    have hsingleton := asymptoticCone_subset_singleton_of_bounded hBounded hd
    exact hd0 (by simpa using hsingleton)
  · intro hNoRay
    by_contra hUnbounded
    have hCone : ∃ d : E, d ≠ 0 ∧ d ∈ (asymptoticCone ℝ S : Set E) :=
      not_bounded_iff_exists_ne_zero_mem_asymptoticCone.mp hUnbounded
    rcases hCone with ⟨d, hd0, hd⟩
    exact hNoRay <| (containsRay_iff_exists_ne_zero_mem_asymptoticCone hS_closed hS_convex).mpr
      ⟨d, hd0, hd⟩

end
end
