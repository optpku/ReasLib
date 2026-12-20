/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Split/DivisionRing.lean
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import ReasLib.Algebra.CentralSimple.Splitting.Degree
public import ReasLib.Algebra.CentralSimple.Splitting.MaximalSubfield
import ReasLib.Tactic.StacksAttribute

/-! # Maximal subfields and finite Galois splitting fields -/

@[expose] public section

universe u v w

open scoped IsMulCommutative

section MaximalSubfield

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D] [Module.Finite k D]
  [Algebra.IsCentral k D]

/-- A maximal commutative subalgebra of a finite central division algebra
is a splitting field. -/
@[stacks 0750]
theorem DivisionRing.isSplit_of_maximal_comm (L : Subalgebra k D) [IsMulCommutative L]
    (hL : Maximal (fun S : Subalgebra k D ↦ IsMulCommutative S) L) :
    Algebra.IsSplit k D L := by
  let : Field ↥L := L.fieldOfIsIntegral
  rw [DivisionRing.split_iff_finrank L.val, ← Subalgebra.isMaximal_comm_iff_finrank]
  exact (Subalgebra.maximal_comm_iff_self_centralizer L).1 hL

end MaximalSubfield

variable {k A k_bar : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A] [IsSimpleRing A]
  [Algebra.IsCentral k A] [Field k_bar] [Algebra k k_bar] [IsAlgClosed k_bar]

/-- **Stacks 0752**, the "in particular" clause: every Brauer class has a finite separable
splitting field. Concretely, every finite central simple `k`-algebra is split by a finite
separable subextension of any chosen algebraic closure. -/
@[stacks 0752 "in particular: every Brauer class has a finite separable splitting field"]
theorem Algebra.IsCentralSimple.exists_finite_sep_split :
    ∃ K : IntermediateField k k_bar, Module.Finite k K ∧
      Algebra.IsSeparable k K ∧ Algebra.IsSplit k A K := by
  obtain ⟨D, _, _, _, _, h⟩ := BrauerGroup.exists_divisionAlgebra (BrauerGroup.mk k A)
  obtain ⟨L, hL, hsep⟩ := DivisionRing.exists_separable_maxSubfield (k := k) (D := D)
  have : IsMulCommutative L := (Subalgebra.le_centralizer_iff_isMulCommutative L).mp hL.ge
  let : Field L := L.fieldOfIsIntegral
  have hs : IsSplit k A L := (isSplit_congr k A D L h).mpr <|
    DivisionRing.isSplit_of_maximal_comm L (L.maximal_comm_iff_self_centralizer.mpr hL)
  let e : L ≃ₐ[k] (IsAlgClosed.lift (M := k_bar) (R := k) (S := L)).fieldRange :=
    AlgEquiv.ofInjectiveField _
  exact ⟨_, Module.Finite.of_injective _ e.symm.toLinearEquiv.injective,
    AlgEquiv.Algebra.isSeparable e, IsSplit.of_algEquiv_right _ _ hs e⟩

/-- Every central simple algebra over a field has a finite Galois splitting field. -/
theorem Algebra.IsCentralSimple.exists_finite_galois_split [Algebra.IsAlgebraic k k_bar] :
    ∃ K : IntermediateField k k_bar, Module.Finite k K ∧ IsGalois k K ∧ Algebra.IsSplit k A K := by
  obtain ⟨K, _, _, hK⟩ := exists_finite_sep_split (k := k) (A := A) (k_bar := k_bar)
  have hk : IsAlgClosure k k_bar := ⟨inferInstance, inferInstance⟩
  set N := IntermediateField.normalClosure k K k_bar with N_def
  use N, inferInstance, ?_
  · exact IsSplit.of_isScalarTower N hK
  have : ∀ f : K →ₐ[k] k_bar, Algebra.IsSeparable k f.fieldRange := fun f ↦
    AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjective f f.toRingHom.injective)
  exact IsGalois.mk (to_isSeparable := IntermediateField.isSeparable_iSup k k_bar)

/-- The finite Galois splitting theorem for a Brauer class. -/
theorem BrauerGroup.exists_finite_galois_splitting_field {k : Type u} [Field k]
    [Small.{v} k] (x : BrauerGroup.{u, v} k) (Ω : Type w) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] :
    ∃ K : IntermediateField k Ω, Module.Finite k K ∧ IsGalois k K ∧
      baseChange k K x = 1 := by
  induction x using BrauerGroup.induction with | h A =>
  obtain ⟨K, hK, hG, hs⟩ := Algebra.IsCentralSimple.exists_finite_galois_split
    (k := k) (A := A) (k_bar := Ω)
  exact ⟨K, hK, hG, (Algebra.isSplit_iff_baseChange_eq_one k A K).mp hs⟩
