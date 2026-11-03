/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import ReasLib.RingTheory.Sequence.Koszul.Regularity

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Set
open scoped Pointwise TensorProduct

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]

/-- Helper for Chap10 Remark 10 69 7 Other types of regular sequences: the finite-family linear
form is the canonical `koszulLinearForm`. -/
noncomputable abbrev koszulFamilyLinearMap {r : ℕ} (f : Fin r → R) :
    (Fin r → R) →ₗ[R] R :=
  koszulLinearForm f

/-- Helper for Chap10 Remark 10 69 7 Other types of regular sequences: the finite-family Koszul
linear form evaluates the basis vector at the corresponding entry of the family. -/
theorem koszulFamilyLinearMap_basis {r : ℕ} (f : Fin r → R) (i : Fin r) :
    koszulFamilyLinearMap f (Pi.basisFun R (Fin r) i) = f i := by
  simp [koszulFamilyLinearMap, koszulLinearForm, Module.piEquiv_apply_apply, Pi.single_apply]

/-- Helper for Remark 10.69.7 (Other types of regular sequences): the positive-cardinality subsets
of `Fin 0` do not exist. -/
theorem powersetCard_fin_zero_isEmpty {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (Set.powersetCard (Fin 0) n) := by
  classical
  -- Any candidate subset of `Fin 0` is empty, so its cardinality cannot be positive.
  refine ⟨fun s => ?_⟩
  have : False := by
    have hs : (s.1 : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
    have hzero : n = 0 := by
      simpa [hs] using s.2.symm
    exact Nat.ne_of_lt hn hzero.symm
  exact this.elim

/-- Helper for Remark 10.69.7 (Other types of regular sequences): every positive exterior power of
the zero free module on `Fin 0` is a zero object. -/
theorem fin_zero_exteriorPower_isZero {n : ℕ} (hn : 1 ≤ n) :
    IsZero ((ModuleCat.of R (Fin 0 → R)).exteriorPower n) := by
  classical
  let b : Module.Basis (Fin 0) R (Fin 0 → R) := Pi.basisFun R (Fin 0)
  haveI : IsEmpty (Set.powersetCard (Fin 0) n) := powersetCard_fin_zero_isEmpty (n := n) hn
  haveI : Subsingleton ↑(((ModuleCat.of R (Fin 0 → R)).exteriorPower n)) := by
    -- Identify the exterior power with functions on the empty basis index set.
    change Subsingleton (⋀[R]^n (Fin 0 → R))
    exact Equiv.subsingleton ((b.exteriorPower n).equivFun).toEquiv
  exact ModuleCat.isZero_of_subsingleton ((ModuleCat.of R (Fin 0 → R)).exteriorPower n)

/-- Helper for Remark 10.69.7 (Other types of regular sequences): subsets of `Fin 1` have
cardinality at most `1`, so no subset has cardinality at least `2`. -/
theorem powersetCard_fin_one_isEmpty {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (Set.powersetCard (Fin 1) n) := by
  classical
  refine ⟨fun s => ?_⟩
  have hs_le : ((s.1 : Finset (Fin 1)).card) ≤ 1 := by
    simpa using Finset.card_le_univ (s := (s.1 : Finset (Fin 1)))
  have hs_card : ((s.1 : Finset (Fin 1)).card) = n := by
    simpa using s.2
  have : False := by
    omega
  exact this.elim

/-- Helper for Remark 10.69.7 (Other types of regular sequences): every exterior power of the
rank-one free module in degree at least `2` is zero. -/
theorem fin_one_exteriorPower_isZero {n : ℕ} (hn : 2 ≤ n) :
    IsZero ((ModuleCat.of R (Fin 1 → R)).exteriorPower n) := by
  classical
  let b : Module.Basis (Fin 1) R (Fin 1 → R) := Pi.basisFun R (Fin 1)
  haveI : IsEmpty (Set.powersetCard (Fin 1) n) := powersetCard_fin_one_isEmpty (n := n) hn
  haveI : Subsingleton ↑(((ModuleCat.of R (Fin 1 → R)).exteriorPower n)) := by
    -- Identify the exterior power with functions on the empty basis index set.
    change Subsingleton (⋀[R]^n (Fin 1 → R))
    exact Equiv.subsingleton ((b.exteriorPower n).equivFun).toEquiv
  exact ModuleCat.isZero_of_subsingleton ((ModuleCat.of R (Fin 1 → R)).exteriorPower n)

/-- Helper for Remark 10.69.7 (Other types of regular sequences): the source-facing family carried
by the singleton list `[r]` is the canonical `Fin.cons` family. -/
theorem singleton_list_get_eq_fin_cons {A : Type u} [CommRing A] {r : A} :
    ([r] : List A).get = (Fin.cons r (Fin.elim0 : Fin 0 → A)) := by
  -- Both sides have exactly one value, namely `r` at the unique index of `Fin 1`.
  ext i
  fin_cases i
  rfl

end RingTheory.Sequence
