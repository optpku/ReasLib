/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import ReasLib.RingTheory.Jacobson.FiniteType

/-!
# Residual finiteness of special linear subgroups

Every finitely generated subgroup of the special linear group over a field is
residually finite. The entries of a finite generating set generate a coefficient
ring over the integers. For each nonidentity element, a maximal ideal with finite
residue field can be chosen so that reduction preserves an entry that differs
from the identity matrix.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 3.
-/

public section

universe u

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {F : Type u} [Field F] {n : ℕ}

/-- A finitely generated subgroup of `SL(n, F)` is residually finite.

The entries of a finite generating set generate a coefficient ring over `ℤ`.
Reduction modulo a maximal ideal of this ring with finite residue field can preserve
a nonzero entry of the difference between a given matrix and the identity.
This is the special linear case of Mal'cev's theorem. -/
theorem residuallyFinite_of_fg (H : Subgroup (SL(n, F))) (hH : H.FG) :
    Group.ResiduallyFinite H := by
  classical
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff H).mp hH
  have : Finite S := hSfin
  let entries : Set F := Set.range fun t : S × Fin n × Fin n ↦ (t.1.val) t.2.1 t.2.2
  let R := Algebra.adjoin ℤ entries
  have hR : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let ι : R →+* F := R.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  let baseChange : SL(n, R) →* SL(n, F) := map ι
  have hbaseChange : Function.Injective baseChange := by
    intro A B h
    apply SpecialLinearGroup.ext A B
    intro i j
    exact hι (congrArg (fun C : SL(n, F) ↦ C i j) h)
  have hle : H ≤ baseChange.range := by
    rw [← hS, Subgroup.closure_le]
    intro A hA
    let B : Matrix (Fin n) (Fin n) R := fun i j ↦
      ⟨A i j, Algebra.subset_adjoin ⟨(⟨A, hA⟩, i, j), rfl⟩⟩
    have hB : ι.mapMatrix B = (A : Matrix (Fin n) (Fin n) F) := rfl
    have hdet : B.det = 1 := by
      apply hι
      rw [ι.map_det, hB, A.prop, map_one]
    exact ⟨⟨B, hdet⟩, Subtype.ext hB⟩
  let lift : H →* SL(n, R) :=
    (MonoidHom.ofInjective hbaseChange).symm.toMonoidHom.comp (Subgroup.inclusion hle)
  have hlift (x : H) : baseChange (lift x) = x.val :=
    MonoidHom.apply_ofInjective_symm hbaseChange (Subgroup.inclusion hle x)
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  have hxLift : lift x ≠ 1 := by
    intro h
    apply hx
    apply Subtype.ext
    calc
      x.val = baseChange (lift x) := (hlift x).symm
      _ = (1 : SL(n, F)) := by rw [h, map_one]
      _ = (1 : H).val := rfl
  obtain ⟨i, j, hij⟩ : ∃ i j, lift x i j ≠ (1 : SL(n, R)) i j := by
    by_contra! h
    exact hxLift (SpecialLinearGroup.ext _ _ h)
  let d := lift x i j - (1 : SL(n, R)) i j
  obtain ⟨M, _, hdM, hfinite⟩ :=
    Ideal.exists_isMaximal_notMem_finite_quotient d (sub_ne_zero.mpr hij)
  let reduce : SL(n, R) →* SL(n, R ⧸ M) := map (Ideal.Quotient.mk M)
  refine ⟨SL(n, R ⧸ M), inferInstance, inferInstance, reduce.comp lift, ?_⟩
  intro h
  apply hdM
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mk M (lift x i j - (1 : SL(n, R)) i j) = 0
  rw [map_sub, sub_eq_zero]
  have hred : reduce (lift x) = reduce 1 := h.trans (map_one reduce).symm
  exact congrArg (fun C : SL(n, R ⧸ M) ↦ C i j) hred

/-- A subgroup of `SL(n, F)` whose carrier is a finitely generated group is residually finite. -/
instance instResiduallyFiniteSubgroupOfFG (H : Subgroup (SL(n, F))) [Group.FG H] :
    Group.ResiduallyFinite H :=
  residuallyFinite_of_fg H ((Group.fg_iff_subgroup_fg H).mp inferInstance)

end Matrix.SpecialLinearGroup
