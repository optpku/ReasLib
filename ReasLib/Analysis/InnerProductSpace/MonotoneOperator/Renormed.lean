/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.MonotoneOperator
public import ReasLib.Analysis.InnerProductSpace.Renormed

/-!
# Maximal monotonicity under a change of inner product

For a self-adjoint, strongly monotone bounded operator `U`, the
inverse-weighted inner product is `(x, y) ↦ ⟪U⁻¹ x, y⟫_ℝ`.
Transporting a set-valued operator to this Hilbert space preserves its graph
under the identification of underlying vectors. The module characterizes
maximal monotonicity by testing graph membership with this weighted pairing.

If `A` is maximally monotone in the original Hilbert space, applying `U`
to the values of `A` gives a maximally monotone operator in the
inverse-weighted space.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

@[expose] public section

open scoped InnerProductSpace

universe u

namespace SetValuedOperator

open ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Transport a set-valued operator to the inverse-weighted Hilbert space by identifying
each input and output with its underlying vector. -/
def renormed (A : SetValuedOperator H H) (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U)
    {α : ℝ} (hU_strong : U.toLinearMap.IsStronglyMonotone α) :
    SetValuedOperator (Renormed U hU_self hU_strong) (Renormed U hU_self hU_strong) :=
  fun x ↦ {u | u.down ∈ A x.down}

/-- The value set in the inverse-weighted space is the preimage of the original value set
under the underlying-vector map. -/
@[simp] theorem renormed_apply (A : SetValuedOperator H H) (U : H →L[ℝ] H)
    (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) (x : Renormed U hU_self hU_strong) :
    A.renormed U hU_self hU_strong x = {u | u.down ∈ A x.down} :=
  rfl

/-- Embedding both coordinates in the renormed space preserves graph membership. -/
@[simp] theorem up_mem_renormed_iff (A : SetValuedOperator H H) (U : H →L[ℝ] H)
    (hU_self : IsSelfAdjoint U) {α : ℝ} (hU_strong : U.toLinearMap.IsStronglyMonotone α)
    (x u : H) :
    Renormed.up U hU_self hU_strong u ∈ A.renormed U hU_self hU_strong
      (Renormed.up U hU_self hU_strong x) ↔ u ∈ A x :=
  Iff.rfl

/-- For a self-adjoint strongly monotone operator `U`, membership in the composition with
`U` is membership in the original value set after applying the inverse to the output. -/
@[simp] theorem mem_comp_iff_inverse_mem
    (A : SetValuedOperator H H) (U : H →L[ℝ] H) {α : ℝ}
    (hU_self : IsSelfAdjoint U) (hU_strong : U.toLinearMap.IsStronglyMonotone α) (x u : H) :
    u ∈ ((U : H → H).toSetValuedOperator.comp A) x ↔ U.inverse u ∈ A x := by
  have hInv := U.isInvertible_of_selfAdjoint_stronglyMonotone hU_self hU_strong
  rw [SetValuedOperator.mem_comp]
  constructor
  · rintro ⟨v, hv, huv⟩
    rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at huv
    subst u
    simpa only [hInv.inverse_apply_self] using hv
  · intro hu
    refine ⟨U.inverse u, hu, ?_⟩
    rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff, hInv.self_apply_inverse]

/-- An operator on an inverse-weighted Hilbert space is maximally monotone exactly when
graph membership is characterized by comparison with every graph point in the
inverse-weighted pairing. -/
theorem maximal_renormed_iff
    (A : SetValuedOperator H H) (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) :
    Maximal IsMonotone (A.renormed U hU_self hU_strong) ↔
      ∀ x u : H, u ∈ A x ↔
        ∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪U.inverse (x - y), u - v⟫_ℝ := by
  rw [SetValuedOperator.maximal_iff_mem_iff]
  constructor
  · intro h x u
    have hxu := h (Renormed.up U hU_self hU_strong x) (Renormed.up U hU_self hU_strong u)
    constructor
    · intro hu y v hv
      have hu' := (up_mem_renormed_iff A U hU_self hU_strong x u).2 hu
      have hv' := (up_mem_renormed_iff A U hU_self hU_strong y v).2 hv
      have hpair := hxu.1 hu' hv'
      change 0 ≤ ⟪Renormed.up U hU_self hU_strong (x - y),
        Renormed.up U hU_self hU_strong (u - v)⟫_ℝ at hpair
      simpa only [Renormed.inner_up_up] using hpair
    · intro hu
      apply (up_mem_renormed_iff A U hU_self hU_strong x u).1
      apply hxu.2
      intro y v hv
      exact hu (y := y.down) (v := v.down) hv
  · intro h x u
    have hxu := h x.down u.down
    constructor
    · intro hu y v hv
      exact hxu.1 hu (y := y.down) (v := v.down) hv
    · intro hu
      apply hxu.2
      intro y v hv
      exact hu (y := Renormed.up U hU_self hU_strong y)
        (v := Renormed.up U hU_self hU_strong v)
        ((up_mem_renormed_iff A U hU_self hU_strong y v).2 hv)

/-- If `A` is maximally monotone on a real Hilbert space and `U` is self-adjoint and
strongly monotone, the composition `U ∘ A` is maximally monotone for the inner product
`(x, y) ↦ ⟪U⁻¹ x, y⟫_ℝ`. -/
theorem maximal_renormed_comp
    (A : SetValuedOperator H H) (U : H →L[ℝ] H) (α : ℝ)
    (hA : Maximal IsMonotone A) (hU_self : IsSelfAdjoint U)
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) :
    Maximal IsMonotone
      (((U : H → H).toSetValuedOperator.comp A).renormed U hU_self hU_strong) := by
  have hInv := U.isInvertible_of_selfAdjoint_stronglyMonotone hU_self hU_strong
  have pair (x y u v : H) :
      ⟪U.inverse (x - y), u - U v⟫_ℝ = ⟪x - y, U.inverse u - v⟫_ℝ := by
    simpa only [hInv.self_apply_inverse] using
      U.inner_inverse_sub_map_sub hU_self hU_strong x y (U.inverse u) v
  rw [maximal_renormed_iff]
  intro x u
  rw [mem_comp_iff_inverse_mem A U hU_self hU_strong]
  constructor
  · intro hu y v hv
    have hv' := (mem_comp_iff_inverse_mem A U hU_self hU_strong y v).1 hv
    have hxy := (SetValuedOperator.Maximal.mem_iff hA x (U.inverse u)).1 hu hv'
    have hpair := pair x y u (U.inverse v)
    rw [hInv.self_apply_inverse] at hpair
    rw [hpair]
    exact hxy
  · intro hu
    apply (SetValuedOperator.Maximal.mem_iff hA x (U.inverse u)).2
    intro y v hv
    have hvU : U v ∈ ((U : H → H).toSetValuedOperator.comp A) y := by
      rw [mem_comp_iff_inverse_mem A U hU_self hU_strong, hInv.inverse_apply_self]
      exact hv
    exact (pair x y u v) ▸ hu hvU

end SetValuedOperator
