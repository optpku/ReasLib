/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/PurelyInseparable/Basic.lean
-/

module

import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Relrank
public import ReasLib.FieldTheory.IntermediateField.GeneratorTower
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import ReasLib.FieldTheory.IntermediateField.Generators
import ReasLib.FieldTheory.IntermediateField.Mapping
import ReasLib.Tactic.StacksAttribute

/-! # Finite towers of purely inseparable extensions
-/

@[expose] public section

add_to_stacks 030M "Second part of 1" separableClosure.isPurelyInseparable
add_to_stacks 09HG IsPurelyInseparable.trans
add_to_stacks 030K "uniqueness" eq_separableClosure
add_to_stacks 030J "algebraic" Algebra.IsAlgebraic
add_to_stacks 030J "separable" Algebra.IsSeparable
add_to_stacks 030J "purely inseparable" IsPurelyInseparable
add_to_stacks 030J "normal" Normal
add_to_stacks 030J "Galois" IsGalois

open IntermediateField

/-- If `x ∉ A` and `x ^ p ∈ A`, where `p` is the exponential characteristic, then
`[A⟮x⟯ : A] = p`. -/
theorem IntermediateField.finrank_adjoin_simple_eq_of_pow_mem {F E : Type*} [Field F] [Field E]
    [Algebra F E] (p : ℕ) [ExpChar E p] {A : IntermediateField F E} {x : E} (hx : x ∉ A)
    (hxp : x ^ p ∈ A) : Module.finrank A A⟮x⟯ = p := by
  obtain rfl | hp := (expChar_is_prime_or_one E p).symm
  · exact absurd (pow_one x ▸ hxp) hx
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : A)) :=
    X_pow_sub_C_irreducible_of_prime hp fun b hb ↦ hx <| by
      rw [← frobenius_inj E p (congr_arg ((↑) : A → E) hb)]
      exact b.2
  rw [finrank_adjoin, ← minpoly.eq_of_irreducible_of_monic hirr (by simp)
    (Polynomial.monic_X_pow_sub_C _ hp.ne_zero), Polynomial.natDegree_X_pow_sub_C]

/-- In a purely inseparable extension, every proper intermediate field contains
a `p`-th power whose root is outside that intermediate field. -/
theorem IsPurelyInseparable.exists_notMem_pow_mem {F E : Type*} [Field F] [Field E]
    [Algebra F E] (p : ℕ) [ExpChar F p] [IsPurelyInseparable F E]
    (A : IntermediateField F E) (hA : A ≠ ⊤) : ∃ x, x ∉ A ∧ x ^ p ∈ A := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := not_forall.mp fun h ↦ hA (top_unique fun x _ ↦ h x)
  obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem A p x
  rw [range_algebraMap, Subalgebra.mem_toSubring, mem_toSubalgebra] at hn
  classical
  let m := Nat.find (p := fun m ↦ x ^ p ^ m ∈ A) ⟨n, hn⟩
  have hm : x ^ p ^ m ∈ A := Nat.find_spec (p := fun m ↦ x ^ p ^ m ∈ A) _
  have hm' (k) : x ^ p ^ k ∈ A → m ≤ k := Nat.find_min' (p := fun m ↦ x ^ p ^ m ∈ A) _
  have hm0 : m ≠ 0 := fun hm0 ↦ by simp [hm0, hx] at hm
  exact ⟨x ^ p ^ (m - 1), by grind, by rw [← pow_mul, ← pow_succ]; grind⟩

/-- A sequence of generators in which each new element has its `p`-th power in
the preceding field but is itself outside it. -/
@[stacks 09HI "finite pth-root tower data"]
def FieldExtension.IsPthRootTower (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) {n : ℕ} (x : Fin n → E) : Prop :=
  adjoin F (Set.range x) = ⊤ ∧
    ∀ i, x i ∉ adjoin F (x '' Set.Iio i) ∧ x i ^ p ∈ adjoin F (x '' Set.Iio i)

open FieldExtension

/-- **Stacks 09HI**.
A finite purely inseparable extension `E/F` of characteristic exponent `p` admits a tower of
generators: there exist `x₀, …, x_{n-1} ∈ E` whose `F`-adjunction is all of `E`, and at each
step `xᵢ` lies outside `F(x₀, …, x_{i-1})` while `xᵢ ^ p` lies inside it. -/
@[stacks 09HI]
theorem IsPurelyInseparable.exists_tower
    (F E : Type*) [Field F] [Field E] [Algebra F E] (p : ℕ) [ExpChar F p]
    [FiniteDimensional F E] [IsPurelyInseparable F E] :
    ∃ (n : ℕ) (x : Fin n → E), IsPthRootTower F p x := by
  -- strong induction on `[E : F]` generalizing `F`
  -- but instead of `F`, we use `(⊥ : IntermediateField F E)` to deal with universe issues
  generalize hf : (⊥ : IntermediateField F E) = F'
  suffices ∃ (n : ℕ) (x : Fin n → E), F' ⊔ adjoin F (Set.range x) = ⊤ ∧
      ∀ i, x i ∉ F' ⊔ adjoin F (x '' Set.Iio i) ∧ x i ^ p ∈ F' ⊔ adjoin F (x '' Set.Iio i) by
    obtain ⟨n, x, hx1, hx2⟩ := this
    refine ⟨n, x, ?_, ?_⟩
    · simpa [← hf] using congr(($hx1).restrictScalars F)
    · simpa [← mem_restrictScalars (K := F) (L' := F'), ← hf] using hx2
  clear hf
  generalize hn : Module.finrank F' E = n
  induction n using Nat.strong_induction_on generalizing F' with | h n ih =>
  have hn0 : 0 < n := hn ▸ Module.finrank_pos (R := F') (M := E)
  by_cases hf : F' = ⊤
  · subst hf
    exact ⟨0, Fin.elim0, by simp, fun i ↦ i.elim0⟩
  obtain ⟨x, hx, hxp⟩ := exists_notMem_pow_mem p F' hf
  let K := F'⟮x⟯
  have hfk : Module.finrank F' K ≠ 1 := bot_eq_top_iff_finrank_eq_one.not.mp <| by
    simpa [K, eq_top_iff, IsConcreteLE.le_iff, mem_bot, Subtype.ext_iff]
      using ⟨x, subset_adjoin _ _ (by simp), hx⟩
  rw [← Module.finrank_mul_finrank _ K] at hn
  have hke : Module.finrank K E < n := hn ▸ (lt_mul_iff_one_lt_left Module.finrank_pos).mpr <| by
    grind [Module.finrank_pos (R := F') (M := K)]
  obtain ⟨n, y, hy1, hy2⟩ := ih _ hke (K.restrictScalars F) rfl
  simp_rw [K, restrictScalars_adjoin_eq_sup, sup_assoc, ← adjoin_union,
    Set.singleton_union] at hy1 hy2
  refine ⟨n + 1, Fin.cons x y, ?_, fun i ↦ ?_⟩
  · simpa using hy1
  · refine i.cases (by simp [Set.Iio, hx, hxp]) fun i ↦ ?_
    have h : Fin.cons x y '' Set.Iio i.succ = insert x (y '' Set.Iio i) := by
      ext; simp [Fin.exists_fin_succ]; grind
    simpa [h] using hy2 i


namespace FieldExtension.IsPthRootTower

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {p n : ℕ} {x : Fin n → E}

/-- The last stage is the entire extension. -/
theorem stageTop (h : IsPthRootTower F p x) : adjoinStage F x (Fin.last n) = ⊤ := by
  have e : adjoinStage.set x (Fin.last n) = Set.range x := by
    ext y
    simp [adjoinStage.set]
  rw [adjoinStage, e, h.1]

/-- The power in the preceding stage has no `p`-th root in that stage. -/
theorem notPthPower [ExpChar F p] (h : IsPthRootTower F p x) (i : Fin n) :
    ¬ ∃ y : adjoinStage F x i.castSucc, (y : E) ^ p = x i ^ p := by
  have := expChar_of_injective_algebraMap (algebraMap F E).injective p
  rintro ⟨y, hy⟩
  exact (h.2 i).1 (frobenius_inj E p hy ▸ y.2 : x i ∈ adjoinStage F x i.castSucc)

/-- Each adjunction in the tower has degree `p`. -/
@[stacks 09HI "each step has degree p"]
theorem finrank_eq [ExpChar F p] (h : IsPthRootTower F p x) (i : Fin n) :
    Module.finrank (adjoin F (x '' Set.Iio i)) (adjoin F (x '' Set.Iio i))⟮x i⟯ = p :=
  have := expChar_of_injective_algebraMap (algebraMap F E).injective p
  finrank_adjoin_simple_eq_of_pow_mem p (h.2 i).1 (h.2 i).2

/-- Consecutive stages have relative degree `p`. -/
theorem relfinrank_eq [ExpChar F p] (h : IsPthRootTower F p x) (i : Fin n) :
    (adjoinStage F x i.castSucc).relfinrank (adjoinStage F x i.succ) = p := by
  rw [adjoinStage_succ, relfinrank_eq_finrank_of_le (by
    intro y hy
    exact (adjoin (adjoinStage F x i.castSucc) {x i}).algebraMap_mem ⟨y, hy⟩)]
  exact h.finrank_eq i

end FieldExtension.IsPthRootTower

/-- A nontrivial purely inseparable extension admits a simple subextension of degree
`p` obtained by adjoining a `p`-th root. No finiteness assumption is needed. -/
theorem IsPurelyInseparable.exists_simple_step {F E : Type*} [Field F] [Field E]
    [Algebra F E] (p : ℕ) [ExpChar F p] [IsPurelyInseparable F E]
    (h : (⊥ : IntermediateField F E) ≠ ⊤) :
    ∃ x : E, Module.finrank F F⟮x⟯ = p ∧ x ^ p ∈ (⊥ : IntermediateField F E) ∧
      ¬ ∃ y : (⊥ : IntermediateField F E), (y : E) ^ p = x ^ p := by
  obtain ⟨x, hx, hxp⟩ := exists_notMem_pow_mem p _ h
  have := expChar_of_injective_algebraMap (algebraMap F E).injective p
  refine ⟨x, ?_, hxp, ?_⟩
  · rw [← relfinrank_bot_left, relfinrank_eq_finrank_of_le bot_le]
    have e : extendScalars (bot_le : (⊥ : IntermediateField F E) ≤ F⟮x⟯) =
        (⊥ : IntermediateField F E)⟮x⟯ := by
      apply restrictScalars_injective F
      simp [restrictScalars_adjoin_eq_sup]
    rw [e, finrank_adjoin_simple_eq_of_pow_mem p hx hxp]
  · rintro ⟨y, hy⟩
    exact hx (frobenius_inj E p hy ▸ y.2)
