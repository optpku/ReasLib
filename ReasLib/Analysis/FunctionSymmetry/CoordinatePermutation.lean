/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Coordinate permutations of tuples and sequences

`permutePrefix` extends a permutation of `Fin n` to a sequence by reindexing its
first `n` coordinates and fixing all later indices. The module gives evaluation
and composition formulas and defines permutation invariance for finite-tuple
maps, sequence maps, and sets of sequences.

Two finite tuples with the same multiplicity at every value differ by a
coordinate permutation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

@[expose] public section

universe u v

/-- Permuting the first `n` coordinates of a sequence by `ρ` and leaving the tail fixed. -/
def permutePrefix {E : Type u} (n : ℕ) (ρ : Equiv.Perm (Fin n)) (x : ℕ → E) : ℕ → E :=
  x ∘ ρ.extendDomain Fin.equivSubtype

/-- At an index in the first `n` coordinates, the reindexed sequence takes its value at `ρ i`. -/
theorem permutePrefix_eval_fin {E : Type u} {n : ℕ} (ρ : Equiv.Perm (Fin n)) (x : ℕ → E)
    (i : Fin n) : permutePrefix n ρ x i = x (ρ i) := by
  exact congrArg x
    (Equiv.Perm.extendDomain_apply_image (e := ρ) (f := Fin.equivSubtype) i)

/-- Restricting a permuted sequence to its first `n` coordinates, for positive `n`, gives the
restriction of the original sequence composed with the finite permutation. -/
theorem permutePrefix_restrict {E : Type u} {n : ℕ+} (ρ : Equiv.Perm (Fin n)) (x : ℕ → E) :
    (fun i : Fin n ↦ permutePrefix (n : ℕ) ρ x i) = (fun i : Fin n ↦ x i) ∘ ρ := by
  funext i
  exact permutePrefix_eval_fin ρ x i

/-- At an index `j` with `n ≤ j`, permuting the first `n` coordinates leaves the value fixed. -/
theorem permutePrefix_eval_tail {E : Type u} {n : ℕ} (ρ : Equiv.Perm (Fin n)) (x : ℕ → E)
    {j : ℕ} (hj : n ≤ j) : permutePrefix n ρ x j = x j := by
  exact congrArg x
    (Equiv.Perm.extendDomain_apply_not_subtype (e := ρ) (f := Fin.equivSubtype)
      (b := j) (h := Nat.not_lt.mpr hj))

/-- Composing prefix reindexings applies the product `τ * ρ` to the first `n` coordinates. -/
theorem permutePrefix_comp_apply {E : Type u} {n : ℕ}
    (ρ τ : Equiv.Perm (Fin n)) (x : ℕ → E) :
    permutePrefix n ρ (permutePrefix n τ x) = permutePrefix n (τ * ρ) x := by
  funext i
  change x ((τ.extendDomain Fin.equivSubtype * ρ.extendDomain Fin.equivSubtype) i) =
    x (((τ * ρ).extendDomain Fin.equivSubtype) i)
  rw [Equiv.Perm.extendDomain_mul]

/-- A map on `n` coordinates is symmetric when it is invariant under every
permutation of its `n` input coordinates. -/
def IsSymmetricMap {E : Type u} {E' : Type v} {n : ℕ} (f : (Fin n → E) → E') : Prop :=
  ∀ ρ : Equiv.Perm (Fin n), ∀ x : Fin n → E, f (x ∘ ρ) = f x

/-- Two finite tuples with the same multiplicity at each value differ by a coordinate
permutation. -/
theorem exists_perm_of_eq_fiber_card {α : Type*} {m : ℕ} {x y : Fin m → α}
    (hcard : ∀ a : α, Nat.card {i // x i = a} = Nat.card {i // y i = a}) :
    ∃ ρ : Equiv.Perm (Fin m), y = x ∘ ρ := by
  let e (a : α) : {i // y i = a} ≃ {i // x i = a} :=
    Classical.choice (Finite.card_eq.mp (hcard a).symm)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩

/-- A map on sequences is `n`-symmetric when permuting the first `n`
coordinates leaves its value unchanged. -/
def IsNSymmetricSequenceMap {E : Type u} {E' : Type v} (n : ℕ) (F : (ℕ → E) → E') : Prop :=
  ∀ ρ : Equiv.Perm (Fin n), ∀ x : ℕ → E, F (permutePrefix n ρ x) = F x

/-- A map on sequences is symmetric when it is `n`-symmetric for every `n : ℕ`. -/
def IsSymmetricSequenceMap {E : Type u} {E' : Type v} (F : (ℕ → E) → E') : Prop :=
  ∀ n : ℕ, IsNSymmetricSequenceMap n F

/-- A set of sequences is `n`-symmetric if permuting its first `n` coordinates does not change
membership. -/
def IsNSymmetricSequenceSet (n : ℕ) (s : Set (ℕ → E)) : Prop :=
  ∀ ρ : Equiv.Perm (Fin n), permutePrefix n ρ ⁻¹' s = s
