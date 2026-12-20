/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Pengfei Hao, Zaiwen Wen
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Extending linearly independent families to bases

The basis produced by `Module.Basis.sumExtend` agrees with the original linearly
independent family on the left summand of its index type. In two finite-dimensional
spaces of equal dimension over a division ring, independent families on a common
finite index type therefore extend to bases with equally many additional vectors.
Matching the two bases gives a linear equivalence sending each vector of the first
family to the corresponding vector of the second.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 1.
-/

public section

/-- `sumExtend` agrees with the original family on the left summand. -/
lemma Module.Basis.sumExtend_apply_inl {ι : Type*} {K : Type*} {V : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {v : ι → V} (hs : LinearIndependent K v) (i : ι) :
    (Module.Basis.sumExtend hs) (Sum.inl i) = v i := by
  classical
  simp [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
  rfl

/-- Extend a nonzero vector `v` in a finite-dimensional space over a division ring
to a basis indexed by a finite type of the same cardinality as the dimension,
with `v` at the designated index `j`. -/
noncomputable def Module.Basis.withVectorAt
    {ι K V : Type*} [Fintype ι] [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (card_ι : Fintype.card ι = Module.finrank K V)
    (j : ι) (v : V) (hv : v ≠ 0) : { b : Module.Basis ι K V // b j = v } := by
  classical
  let s : Set V := {v}
  have hs : LinearIndepOn K id s := by
    simpa [s] using (LinearIndepOn.singleton (R := K) (v := id) hv)
  let b := Module.Basis.extend hs
  let idxV : hs.extend (Set.subset_univ s) :=
    ⟨v, hs.subset_extend (Set.subset_univ s) (by simp [s])⟩
  have finiteIndex : Finite (hs.extend (Set.subset_univ s)) :=
    Module.Finite.finite_basis b
  have hcard : Fintype.card ι = Nat.card (hs.extend (Set.subset_univ s)) :=
    card_ι.trans (Module.finrank_eq_nat_card_basis b)
  let e₀ := (Fintype.equivFinOfCardEq hcard).trans (@Finite.equivFin _ finiteIndex).symm
  let e := e₀.trans (Equiv.swap (e₀ j) idxV)
  refine ⟨b.reindex e.symm, ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  change b (Equiv.swap (e₀ j) idxV (e₀ j)) = v
  rw [Equiv.swap_apply_left]
  exact Module.Basis.extend_apply_self hs idxV

/-- Linearly independent families on a common finite index type in finite-dimensional
spaces of equal finrank can be matched by a linear equivalence. Extend both families to
bases and match the additional basis vectors using equality of their cardinalities. -/
theorem LinearIndependent.exists_linearEquiv_map
    {ι K V W : Type*} [DivisionRing K] [Finite ι]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {v : ι → V} {w : ι → W} (hv : LinearIndependent K v) (hw : LinearIndependent K w)
    (hrank : Module.finrank K V = Module.finrank K W) :
    ∃ e : V ≃ₗ[K] W, ∀ i, e (v i) = w i := by
  classical
  let b := Module.Basis.sumExtend hv
  let c := Module.Basis.sumExtend hw
  have finiteB : Finite (Module.Basis.sumExtendIndex hv) :=
    @Finite.of_injective _ _ (Module.Finite.finite_basis b)
      (Sum.inr : Module.Basis.sumExtendIndex hv → ι ⊕ Module.Basis.sumExtendIndex hv)
      Sum.inr_injective
  have finiteC : Finite (Module.Basis.sumExtendIndex hw) :=
    @Finite.of_injective _ _ (Module.Finite.finite_basis c)
      (Sum.inr : Module.Basis.sumExtendIndex hw → ι ⊕ Module.Basis.sumExtendIndex hw)
      Sum.inr_injective
  have hsum : Nat.card (ι ⊕ Module.Basis.sumExtendIndex hv) =
      Nat.card (ι ⊕ Module.Basis.sumExtendIndex hw) := by
    rw [← Module.finrank_eq_nat_card_basis b, ← Module.finrank_eq_nat_card_basis c, hrank]
  rw [@Nat.card_sum ι _ ‹Finite ι› finiteB, @Nat.card_sum ι _ ‹Finite ι› finiteC] at hsum
  have hcard := Nat.add_left_cancel hsum
  let e := (@Finite.equivFin _ finiteB).trans
    ((finCongr hcard).trans (@Finite.equivFin _ finiteC).symm)
  let indexEquiv := Equiv.sumCongr (Equiv.refl ι) e
  refine ⟨b.equiv c indexEquiv, ?_⟩
  intro i
  calc
    b.equiv c indexEquiv (v i) = b.equiv c indexEquiv (b (Sum.inl i)) := by
      rw [Module.Basis.sumExtend_apply_inl]
    _ = c (Sum.inl i) := by simp [indexEquiv]
    _ = w i := Module.Basis.sumExtend_apply_inl hw i
