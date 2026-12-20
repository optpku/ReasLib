/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Split/Finrank.lean
  StacksCore/Algebra/Split/Embedding.lean
-/

module

public import ReasLib.Algebra.CentralSimple.BrauerGroup.Degree
public import ReasLib.Algebra.CentralSimple.Centralizer.MaximalCommutative
public import ReasLib.Algebra.CentralSimple.Splitting.Criterion
public import ReasLib.LinearAlgebra.Matrix.ModuleMap
import ReasLib.Tactic.StacksAttribute

/-! # Splitting fields, degree and embeddings -/

@[expose] public section

open scoped TensorProduct
open Algebra.IsCentralSimple Matrix.Module

universe u v w

section Embedding

variable {k A L : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
  [Field L] [Algebra k L] (f : L →ₐ[k] A)

include f in
/-- An embedded field of degree `√[A : k]` splits the central simple algebra `A`.
Give `A` its right `L`-action. Left multiplication then identifies the base
change with the entire endomorphism algebra over `L`. -/
lemma Algebra.IsCentralSimple.split_of_finrank [IsSimpleRing A] [Algebra.IsCentral k A]
    (hL : Module.finrank k A = Module.finrank k L * Module.finrank k L) :
    Algebra.IsSplit k A L := by
  let ρ := f.toOpposite fun a b ↦ (Commute.all a b).map f
  let : Module L A := Module.compHom _ ρ.toRingHom
  have : IsScalarTower k L A :=
    ⟨fun c l a ↦ show a * f (c • l) = c • (a * f l) by simp⟩
  have : SMulCommClass A L A := ⟨fun a l x ↦ (mul_assoc a x (f l)).symm⟩
  have : Module.Finite L A := Module.Finite.right k L A
  have : Module.Finite k L := Module.Finite.of_injective f.toLinearMap f.toRingHom.injective
  have hrank : Module.finrank L A = Module.finrank k L :=
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos ((Module.finrank_mul_finrank k L A).trans hL)
  let φ := AlgHom.liftEquiv k L A (Module.End L A) (Algebra.lsmul k L A)
  refine ⟨Module.finrank L A, Module.finrank_pos.ne', ⟨AlgEquiv.trans ?_
    (algEquivMatrix (Module.finBasis L A))⟩⟩
  exact AlgEquiv.ofBijective φ (φ.bijective_of_finrank_eq (by
    rw [Module.finrank_baseChange, Module.finrank_linearMap, hrank, hL]))

include f in
/-- A field embedding into a finite-dimensional central simple algebra has degree at most the
degree of the algebra: the range is a commutative simple subalgebra contained in its own
centralizer, whose dimensions are complementary. -/
private lemma finrank_le_degree [IsSimpleRing A] [Algebra.IsCentral k A] :
    Module.finrank k L ≤ degree k A := by
  have finj : Function.Injective f := f.toRingHom.injective
  have : IsSimpleRing ↥f.range :=
    .of_ringEquiv (AlgEquiv.ofInjective f finj).toRingEquiv inferInstance
  have : IsMulCommutative ↥f.range := ⟨⟨by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext (by simp [← map_mul, mul_comm])⟩⟩
  have hrange : Module.finrank k ↥f.range = Module.finrank k L :=
    ((AlgEquiv.ofInjective f finj).toLinearEquiv.finrank_eq).symm
  have h27 := Subalgebra.finrank_centralizer_mul_finrank (F := k) (A := A) f.range
  rw [hrange] at h27
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
  rw [degree_sq_eq_finrank k A, pow_two, ← h27]
  exact Nat.mul_le_mul_right _ (hrange ▸ Submodule.finrank_mono
    (Subalgebra.toSubmodule.le_iff_le.2
      ((Subalgebra.le_centralizer_iff_isMulCommutative f.range).2 inferInstance)))

end Embedding

namespace Algebra.IsSplit

variable {K : Type u} {L : Type w} {E : Type v} [Field K] [Field L] [Algebra K L] [DivisionRing E] [Algebra K E]
  {d : ℕ} (e : L ⊗[K] E ≃ₐ[L] Matrix (Fin d) (Fin d) L)

/-- The action of `E` on the column module `Fin d → L` through the splitting `e` and the
matrix action on columns. -/
private abbrev colMod : Module E (Fin d → L) :=
  Module.compHom _ (e.toAlgHom.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := E)).toRingHom)

private lemma colMod_smul_def (x : E) (v : Fin d → L) :
    let := colMod e
    (x • v : Fin d → L) = e (1 ⊗ₜ[K] x) • v := rfl

private lemma colMod_isScalarTower :
    let := colMod e
    IsScalarTower K E (Fin d → L) := by
  let := colMod e
  refine .of_algebraMap_smul fun k v ↦ ?_
  rw [colMod_smul_def, show (1 : L) ⊗ₜ[K] algebraMap K E k
      = algebraMap L (L ⊗[K] E) (algebraMap K L k) by
    rw [← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K L (L ⊗[K] E)], e.commutes]
  ext i
  simp [Matrix.algebraMap_matrix_apply, Algebra.smul_def]

private lemma colMod_smulCommClass :
    let := colMod e
    SMulCommClass L E (Fin d → L) := by
  let := colMod e
  exact ⟨fun l x v ↦ (Matrix.mulVec_smul (e (1 ⊗ₜ[K] x)) l v).symm⟩

private lemma colMod_smulCommClass' :
    let := colMod e
    SMulCommClass E K (Fin d → L) := by
  let := colMod e
  have := colMod_smulCommClass e
  refine ⟨fun x k v ↦ ?_⟩
  rw [← algebraMap_smul L k v, ← algebraMap_smul L k (x • v)]
  exact (smul_comm _ _ _).symm

/-- The dimension count: `[L : K] = d · dim_E W` for the column module `W`. In particular
the degree `d` of `E` divides `[L : K]`. -/
private lemma finrank_eq_mul (hd : d ≠ 0) :
    let := colMod e
    Module.finrank K L = d * Module.finrank E (Fin d → L) := by
  let := colMod e
  have := colMod_isScalarTower e
  have h1 : Module.finrank K L * d = Module.finrank K (Fin d → L) := by
    rw [← Module.finrank_mul_finrank K L (Fin d → L)]
    congr 1
    simp
  have h2 : Module.finrank K (Fin d → L)
      = d * d * Module.finrank E (Fin d → L) := by
    rw [← finrank_eq L e, Module.finrank_mul_finrank K E (Fin d → L)]
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) ?_
  rw [h1, h2]
  ring

/-- The degree of a split central division algebra divides the degree of every
finite splitting field. For an infinite extension the finrank is zero. -/
@[stacks 0751]
theorem degree_dvd_finrank (h : Algebra.IsSplit K E L) :
    degree K E ∣ Module.finrank K L := by
  obtain ⟨d, hd, ⟨e⟩⟩ := h
  rw [← matrix_size_eq_degree L e]
  exact ⟨_, finrank_eq_mul e hd⟩

/-- A field embedded in a central division algebra splits it precisely when its
degree is the degree of the division algebra. -/
lemma _root_.DivisionRing.split_iff_finrank {E : Type*} [DivisionRing E] [Algebra K E]
    [Module.Finite K E] [Algebra.IsCentral K E]
    (g : L →ₐ[K] E) :
    Algebra.IsSplit K E L ↔ Module.finrank K E = Module.finrank K L * Module.finrank K L := by
  refine ⟨fun h ↦ ?_, split_of_finrank g⟩
  have : Module.Finite K L := Module.Finite.of_injective g.toLinearMap g.toRingHom.injective
  have he := le_antisymm (finrank_le_degree g) (Nat.le_of_dvd Module.finrank_pos h.degree_dvd_finrank)
  rw [he, ← pow_two, degree_sq_eq_finrank K E]

include e in
/-- Scalar multiplication embeds `L` into the endomorphisms of the column
space over `E`. Expressing those endomorphisms as matrices gives a
representative over the opposite division algebra in the universe of `E`. -/
private lemma exists_matrix_embedding [FiniteDimensional K L] [FiniteDimensional K E]
    (hd : d ≠ 0) :
    ∃ (m : ℕ) (_ : NeZero m) (_ : L →ₐ[K] Matrix (Fin m) (Fin m) Eᵐᵒᵖ),
      Module.finrank K (Matrix (Fin m) (Fin m) Eᵐᵒᵖ) = Module.finrank K L ^ 2 := by
  let := colMod e
  have := colMod_isScalarTower e
  have := colMod_smulCommClass e
  have := colMod_smulCommClass' e
  have : Module.Finite E (Fin d → L) := Module.Finite.right K E _
  have : NeZero d := ⟨hd⟩
  let φ := (Module.finBasis E (Fin d → L)).endAlgEquivMatrixOpposite K
  refine ⟨_, ⟨Module.finrank_pos.ne'⟩, φ.toAlgHom.comp (Algebra.lsmul K E _), ?_⟩
  rw [finrank_eq_mul e hd, Module.finrank_matrix, Fintype.card_fin,
    ← (MulOpposite.opLinearEquiv (R := K) (M := E)).finrank_eq, finrank_eq L e]
  ring

/-- A finite splitting field embeds into a representative of the Brauer class
whose dimension is the square of the extension degree. -/
@[stacks 074Z "(1) ⇒ (2)"]
theorem exists_embedding {A : Type v} [Ring A] [Algebra K A] [FiniteDimensional K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K L]
    (hs : Algebra.IsSplit K A L) :
    ∃ (B : Type v) (_ : Ring B) (_ : Algebra K B) (_ : FiniteDimensional K B)
      (_ : IsSimpleRing B) (_ : Algebra.IsCentral K B) (_ : L →ₐ[K] B),
      BrauerGroup.mk K B = BrauerGroup.mk K A ∧
      Module.finrank K B = Module.finrank K L ^ 2 := by
  obtain ⟨D, _, _, _, _, h⟩ := BrauerGroup.exists_divisionAlgebra (BrauerGroup.mk K A)
  obtain ⟨d, hd, ⟨iso⟩⟩ := ((isSplit_congr K A D L h).mp hs).op
  obtain ⟨m, _, ι, hdim⟩ := exists_matrix_embedding iso hd
  refine ⟨Matrix (Fin m) (Fin m) Dᵐᵒᵖᵐᵒᵖ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ι, ?_, hdim⟩
  rw [BrauerGroup.mk_matrix, h]
  exact BrauerGroup.mk_congr (AlgEquiv.opOp K D).symm

/-- Splitting is equivalent to embedding into a Brauer-equivalent algebra
of the prescribed dimension. -/
@[stacks 074Z]
theorem _root_.Algebra.isSplit_iff_exists_similar {A : Type v} [Ring A] [Algebra K A]
    [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K L] :
    Algebra.IsSplit K A L ↔
      ∃ (B : Type v) (_ : Ring B) (_ : Algebra K B) (_ : FiniteDimensional K B)
        (_ : IsSimpleRing B) (_ : Algebra.IsCentral K B) (_ : L →ₐ[K] B),
        BrauerGroup.mk K B = BrauerGroup.mk K A ∧
        Module.finrank K B = Module.finrank K L ^ 2 := by
  refine ⟨exists_embedding, ?_⟩
  rintro ⟨B, _, _, _, _, _, ιB, hB1, hB2⟩
  exact (Algebra.isSplit_congr K B A L hB1).1
    (Algebra.IsCentralSimple.split_of_finrank ιB (by rw [hB2, pow_two]))

end Algebra.IsSplit
