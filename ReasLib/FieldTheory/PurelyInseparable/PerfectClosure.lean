/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/PurelyInseparable/PerfectClosure.lean
-/

module

import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import ReasLib.Algebra.Algebra.Subalgebra.ScalarTower
import ReasLib.Data.Finset.Singleton
import ReasLib.Tactic.StacksAttribute

/-! # Perfect closure -/

@[expose] public section

add_to_stacks 030M perfectClosure
add_to_stacks 09HE "1" perfectClosure
add_to_stacks 030M "First part of 2" perfectClosure.isPurelyInseparable
add_to_stacks 030M "First part of 3" separableClosure_inf_perfectClosure

open IntermediateField Polynomial Finset

namespace PerfectClosure

/-! The canonical notation for the perfect closure inside `AlgebraicClosure`. -/
scoped notation:max K "ᵖᵉʳᶠ" => perfectClosure K (AlgebraicClosure K)

end PerfectClosure

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Normality identifies the purely inseparable part with the field fixed by all automorphisms. -/
theorem perfectClosure_eq_fixedField_top_of_normal [Normal F E] :
    perfectClosure F E = fixedField ⊤ := by
  ext x
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  classical
  rw [mem_fixedField_iff, mem_perfectClosure_iff_natSepDegree_eq_one,
    natSepDegree_eq_of_splits (E := E) _ (Normal.splits ‹_› _),
    card_eq_one_iff_of_mem (x := x) (by simp [minpoly.ne_zero hx])]
  simp_rw [Finset.ext_iff, Multiset.mem_toFinset, ← isConjRoot_iff_mem_minpoly_aroots hx,
    mem_singleton, IsConjRoot.comm (x := x), isConjRoot_iff_exists_algEquiv,
    Subgroup.mem_top, true_implies]
  exact ⟨fun h g ↦ (h _).mp ⟨g, rfl⟩, by aesop⟩

noncomputable instance (priority := high) perfectClosure.algebra
    (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] :
    Algebra (perfectClosure F E) (perfectClosure F K) :=
  Algebra.ofMapLE <| perfectClosure.map_le_of_algHom (Algebra.algHom F E K)

instance perfectClosure.isScalarTower (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] :
    IsScalarTower (perfectClosure F E) (perfectClosure F K) K :=
  IsScalarTower.ofMapLE <| perfectClosure.map_le_of_algHom (Algebra.algHom F E K)

instance perfectClosure.isSeparable [Normal F E] : Algebra.IsSeparable (perfectClosure F E) E where
  isSeparable' x := by
    -- first reduce to the finite (normal) case
    let N := normalClosure F F⟮x⟯ E
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) x)
    suffices IsSeparable (perfectClosure F N) x from this.tower_top _
    have hxN : x ∈ N := le_normalClosure _ <| subset_adjoin _ _ (by simp)
    suffices Algebra.IsSeparable (perfectClosure F N) N from
      (Algebra.IsSeparable.isSeparable (perfectClosure F N) (⟨x, hxN⟩ : N)).map
        (Algebra.algHom _ _ E) (RingHom.injective _)
    -- then use finite Galois theory
    rw [perfectClosure_eq_fixedField_top_of_normal]
    exact FixedPoints.isSeparable _ _

/-- **Stacks 030M** (second part of 2).
For a normal field extension `E/F`, the extension `E` over the perfect closure of `F`
in `E` is Galois. -/
@[stacks 030M "Second part of 2"]
instance perfectClosure.isGalois [Normal F E] : IsGalois (perfectClosure F E) E where

theorem perfectClosure_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) [Algebra.IsSeparable L E] : perfectClosure F E ≤ L := by
  rintro x ⟨n, y, hyx⟩
  have : x ∈ perfectClosure L E := ⟨n, algebraMap F L y, by
    simp [hyx, ringExpChar.eq L (ringExpChar F)]⟩
  rw [perfectClosure.eq_bot_of_isSeparable L E] at this
  simpa [mem_bot]

/-- This theorem requires the assumption `Algebra.IsSeparable (perfectClosure F E) E`, which is
true if `E/F` is separable, or if `E/F` is normal. It is not true in general. -/
theorem perfectClosure_le_iff
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsSeparable (perfectClosure F E) E]
    (L : IntermediateField F E) :
    perfectClosure F E ≤ L ↔ Algebra.IsSeparable L E := by
  refine ⟨fun h ↦ ?_, fun _ ↦ perfectClosure_le _⟩
  let := (Subalgebra.inclusion h).toAlgebra
  have : IsScalarTower (perfectClosure F E) L E := .of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.isSeparable_tower_top_of_isSeparable (perfectClosure F E) _ _

/-- This theorem is the "uniqueness" part of a characterisation of `perfectClosure`. Note that
the "existence part" might not hold, i.e. in general we do not necessarily have
`Algebra.IsSeparable (perfectClosure F E) E`. -/
theorem eq_perfectClosure {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) [IsPurelyInseparable F L] [Algebra.IsSeparable L E] :
    L = perfectClosure F E :=
  le_antisymm (le_perfectClosure F E L) (perfectClosure_le L)

/-- **Stacks 030M** (second part of 3).
For a normal field extension `E/F`, the separable closure and the perfect closure of
`F` in `E` together generate the whole extension `E`. -/
@[stacks 030M "Second part of 3"]
theorem separableClosure_sup_perfectClosure [Normal F E] :
    separableClosure F E ⊔ perfectClosure F E = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
  let L := separableClosure F E ⊔ perfectClosure F E
  have : Algebra.IsSeparable L E := (perfectClosure_le_iff _).mp (by simp [L])
  have : IsPurelyInseparable L E := (separableClosure_le_iff _ _ _).mp (by simp [L])
  let ⟨x, hx⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable L E x
  hx ▸ x.2

/-- In a normal extension the elements of the relative perfect closure are precisely
those fixed by every automorphism. -/
theorem mem_perfectClosure_iff_forall_aut [Normal F E] {x : E} :
    x ∈ perfectClosure F E ↔ ∀ σ : Gal(E/F), σ x = x := by
  simp [perfectClosure_eq_fixedField_top_of_normal, mem_fixedField_iff]

/-- The relative perfect closure is closed under further purely inseparable adjunctions. -/
theorem perfectClosure.eq_bot_over : perfectClosure (perfectClosure F E) E = ⊥ := by
  let K := perfectClosure F E
  have : IsPurelyInseparable F ↥((perfectClosure K E).restrictScalars F) :=
    IsPurelyInseparable.trans (F := F) (E := K) (K := perfectClosure K E)
  exact bot_unique fun x hx ↦ mem_bot.mpr
    ⟨⟨x, le_perfectClosure F E ((perfectClosure K E).restrictScalars F) hx⟩, rfl⟩

/-- A normal extension is the compositum of its linearly disjoint separable
and purely inseparable parts. -/
theorem separableClosure_linearDisjoint_and_sup_perfectClosure [Normal F E] :
    (separableClosure F E).LinearDisjoint (perfectClosure F E) ∧
      separableClosure F E ⊔ perfectClosure F E = ⊤ :=
  ⟨(separableClosure F E).linearDisjoint_of_isPurelyInseparable_of_isSeparable _,
    separableClosure_sup_perfectClosure F E⟩
