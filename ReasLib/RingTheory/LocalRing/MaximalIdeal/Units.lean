/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/LocalRing/MaximalIdeal/Basic.lean
-/

module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import ReasLib.RingTheory.Ideal.Nontrivial
import ReasLib.Tactic.StacksAttribute

/-! # Local rings and units outside the maximal ideal
-/

@[expose] public section

add_to_stacks 07BI "`∃! I, I.IsMaximal` — the Stacks project's own phrasing of the definition
  of a local ring, which Mathlib derives from its `a + b = 1` formulation."
  IsLocalRing.maximal_ideal_unique

open IsLocalRing

/-- **Stacks 00E9**, clause (1) ⇔ (3): a ring is local if and only if it has a maximal ideal
`m` such that every element outside `m` is a unit.

The forward direction takes `m` to be `IsLocalRing.maximalIdeal R`, where being outside `m` is
*definitionally* being a unit (`IsLocalRing.notMem_maximalIdeal`). The reverse direction cannot
use `IsLocalRing.of_unique_max_ideal` directly — that wants uniqueness, which is not assumed —
so it goes through `IsLocalRing.of_nonunits_add`: the hypothesis says every nonunit lies in `m`,
and `m` is closed under addition. Nontriviality comes from `m ≠ ⊤`. -/
@[stacks 00E9 "(1) ⇔ (3)"]
theorem isLocalRing_iff_exists_maximal_isUnit {R : Type*} [CommSemiring R] :
    IsLocalRing R ↔ ∃ m : Ideal R, m.IsMaximal ∧ ∀ x : R, x ∉ m → IsUnit x := by
  refine ⟨fun _ ↦ ⟨maximalIdeal R, maximalIdeal.isMaximal R, fun _ h ↦ notMem_maximalIdeal.1 h⟩,
    fun ⟨m, hm, h⟩ ↦ have := hm.nontrivial; of_nonunits_add fun a b ha hb hu => ?_⟩
  refine hm.ne_top (m.eq_top_of_isUnit_mem (m.add_mem ?_ ?_) hu) <;> by_contra hc <;> simp_all
