/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/MvRatFunc/Rank.lean
  StacksCore/FieldTheory/RatFunc/Rank.lean
  StacksCore/FieldTheory/MvRatFunc/EssFiniteType.lean
-/

module

public import Mathlib.FieldTheory.MvRatFunc.Rank
public import Mathlib.RingTheory.EssentialFiniteness
public import ReasLib.FieldTheory.MvRatFunc.Basic
import ReasLib.SetTheory.Cardinal.Basic
import ReasLib.Tactic.StacksAttribute

/-! # Rank and finite generation of rational function fields -/

add_to_stacks 0BU1 Algebra.instEssFiniteTypeLocalization

@[expose] public section

open Cardinal

namespace MvRatFunc

@[stacks 0BU1]
theorem not_moduleFinite (F σ : Type*) [Field F] [Nonempty σ] :
    ¬Module.Finite F (MvRatFunc σ F) := by
  rw [← Module.rank_lt_aleph0_iff, rank_eq_max_lift]
  simp

end MvRatFunc

open MvRatFunc

@[stacks 09G6]
theorem RatFunc.rank_eq_max (F : Type*) [Field F] : Module.rank F (RatFunc F) = #F ⊔ ℵ₀ := by
  rw [(ofRatFunc F).toLinearEquiv.rank_eq, rank_eq_max_lift]
  simp [one_le F]
