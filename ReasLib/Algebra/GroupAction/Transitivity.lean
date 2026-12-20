/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Transitive group actions

A transitive action is a pretransitive action on a nonempty carrier. For a group
action this is equivalent to the existence of a point whose orbit is the whole
carrier. Transitivity is preserved by compatible equivalences of the acting
groups and their carriers. In a pretransitive group action, freeness is
equivalent to triviality of the stabilizer of a chosen point.
-/

namespace MulAction

/-- An action is transitive when its carrier is nonempty and the action is pretransitive. -/
public def IsTransitive (G : Type u) (S : Type v) [SMul G S] : Prop :=
  Nonempty S ∧ IsPretransitive G S

variable {G : Type u} {S : Type v} [Group G] [MulAction G S]

/-- A group action is transitive exactly when some point has the whole space as its orbit. -/
public theorem isTransitive_iff_exists_orbit_eq_univ :
    IsTransitive G S ↔ ∃ s : S, orbit G s = Set.univ := by
  constructor
  · rintro ⟨hS, hG⟩
    -- Local instance justification (proof-local temporary data): use the supplied pretransitivity proof for Mathlib's instance-based orbit lemma.
    letI : IsPretransitive G S := hG
    obtain ⟨s⟩ := hS
    exact ⟨s, orbit_eq_univ G s⟩
  · rintro ⟨s, hs⟩
    exact ⟨⟨s⟩, (isPretransitive_iff_orbit_eq_univ s).2 hs⟩

/-- Transitivity is definitionally equivalent to nonemptiness and pretransitivity. -/
public theorem isTransitive_iff_nonempty_pretransitive :
    IsTransitive G S ↔ Nonempty S ∧ IsPretransitive G S :=
  Iff.rfl

/-- Transport transitivity across a compatible equivalence of acting groups and underlying sets. -/
public theorem IsTransitive.of_mulEquiv
    {H : Type*} [Group H] {K : Type*} [Group K]
    {X : Type*} [MulAction H X] {Y : Type*} [MulAction K Y]
    (eH : H ≃* K) (eX : X ≃ Y)
    (hcompat : ∀ g x, eX (g • x) = eH g • eX x)
    (h : IsTransitive H X) :
    IsTransitive K Y := by
  rcases h with ⟨hX, hpre⟩
  let f : X →ₑ[eH] Y :=
    { toFun := eX
      map_smul' := hcompat }
  have hf : Function.Bijective f := eX.bijective
  refine ⟨hX.map eX, ?_⟩
  exact (MulAction.isPretransitive_congr eH.surjective hf).mp hpre

/-- Transitivity is invariant under a compatible equivalence of acting groups and underlying
sets. -/
public theorem isTransitive_iff_of_mulEquiv
    {H : Type*} [Group H] {K : Type*} [Group K]
    {X : Type*} [MulAction H X] {Y : Type*} [MulAction K Y]
    (eH : H ≃* K) (eX : X ≃ Y)
    (hcompat : ∀ g x, eX (g • x) = eH g • eX x) :
    IsTransitive H X ↔ IsTransitive K Y := by
  constructor
  · exact IsTransitive.of_mulEquiv eH eX hcompat
  · intro h
    refine IsTransitive.of_mulEquiv eH.symm eX.symm ?_ h
    intro k y
    apply eX.injective
    simpa using (hcompat (eH.symm k) (eX.symm y)).symm

/-- A pretransitive group action is free if and only if the stabilizer of a chosen point
is trivial. -/
public theorem isCancelSMul_iff_stabilizer_eq_bot_of_isPretransitive
    [IsPretransitive G S] (s : S) : IsCancelSMul G S ↔ stabilizer G s = ⊥ := by
  constructor
  · intro hfree
    exact (_root_.isCancelSMul_iff_stabilizer_eq_bot.mp hfree) s
  · intro hs
    apply _root_.isCancelSMul_iff_stabilizer_eq_bot.mpr
    intro t
    -- Pretransitivity makes every stabilizer a conjugate of the chosen one.
    obtain ⟨g, rfl⟩ := (isPretransitive_iff_base s).mp ‹IsPretransitive G S› t
    rw [stabilizer_smul_eq_stabilizer_map_conj, hs, Subgroup.map_bot]

end MulAction
