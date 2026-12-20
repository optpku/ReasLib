/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Split/Basic.lean
-/

module

public import ReasLib.Algebra.CentralSimple.BrauerGroup.BaseChange
public import ReasLib.Algebra.CentralSimple.BrauerGroup.DivisionRepresentative
public import ReasLib.Algebra.CentralSimple.Splitting.Basic
public import ReasLib.RingTheory.SimpleModule.WedderburnArtin

/-! # Splitting and the Brauer group -/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra

open BrauerGroup

variable (K : Type u) (A : Type v) (L : Type w) [Field K] [Ring A] [Algebra K A]
  [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] [Field L] [Algebra K L]

/-- If a matrix algebra over `L ⊗[K] A` is isomorphic to one over `L`, then `L` splits the
central simple algebra `A`. -/
private theorem isSplit_of_matrix_equiv {K : Type u} {A : Type v} {L : Type w} [Field K] [Ring A]
    [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] [Field L]
    [Algebra K L] {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (e : Matrix (Fin n) (Fin n) (L ⊗[K] A) ≃ₐ[L] Matrix (Fin m) (Fin m) L) : IsSplit K A L := by
  have : IsArtinianRing (L ⊗[K] A) := IsArtinianRing.of_finite L _
  obtain ⟨p, hp, D, _, _, ⟨wdb⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing L (R := L ⊗[K] A)
  have : NeZero (n * p) := ⟨Nat.mul_ne_zero hn hp.out⟩
  have : NeZero m := ⟨hm⟩
  have e' : Matrix (Fin (n * p)) (Fin (n * p)) D ≃ₐ[L] Matrix (Fin m) (Fin m) L :=
    (Matrix.compFinAlgEquiv n p D L).symm.trans <| wdb.symm.mapMatrix.trans e
  obtain ⟨isoD⟩ := IsSimpleRing.nonempty_algEquiv_of_matrix L
    (Matrix (Fin m) (Fin m) L) e'.symm AlgEquiv.refl
  exact ⟨p, hp.out, ⟨wdb.trans isoD.mapMatrix⟩⟩

/-- A field splits `A` precisely when extension of scalars kills its Brauer class. -/
theorem isSplit_iff_baseChange_eq_one [Small.{v} K] :
    IsSplit K A L ↔ baseChange K L (BrauerGroup.mk K A) = 1 := by
  rw [baseChange_mk]
  constructor
  · rintro ⟨n, hn, ⟨e⟩⟩
    have : NeZero n := ⟨hn⟩
    exact mk_eq_one_of_equiv_matrix e
  · intro h
    obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := (mk_eq_mk (B := Shrink.{max w v} L)).mp h
    exact isSplit_of_matrix_equiv hn hm (e.trans (Shrink.algEquiv L L).mapMatrix)

/-- Splitting is invariant under Brauer equivalence. -/
theorem isSplit_congr (K : Type u) (A B : Type v) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [IsSimpleRing A] [Algebra.IsCentral K A] [Ring B] [Algebra K B]
    [IsSimpleRing B] [Algebra.IsCentral K B] [FiniteDimensional K B]
    (L : Type w) [Field L] [Algebra K L]
    (h : BrauerGroup.mk K A = BrauerGroup.mk K B) :
    IsSplit K A L ↔ IsSplit K B L := by
  have : Small.{v} K := small_of_injective (algebraMap K A).injective
  rw [isSplit_iff_baseChange_eq_one, isSplit_iff_baseChange_eq_one, h]

/-- Matrix algebras have the same splitting fields as their coefficient algebra. -/
theorem isSplit_matrix_iff (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsSplit K (Matrix ι ι A) L ↔ IsSplit K A L := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_pos.ne'⟩
  let e := Matrix.reindexAlgEquiv K A (Fintype.equivFin ι)
  rw [← isSplit_congr K _ A L (mk_matrix A (Fin (Fintype.card ι)))]
  exact ⟨fun h ↦ h.of_algEquiv L e, fun h ↦ h.of_algEquiv L e.symm⟩

end Algebra
