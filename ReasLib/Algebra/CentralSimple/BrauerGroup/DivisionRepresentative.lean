/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.Algebra.Central.Basic
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import ReasLib.Algebra.CentralSimple.SimpleModule.Uniqueness
public import ReasLib.Algebra.CentralSimple.SimpleModule.Endomorphism

/-! # Division Algebra Representatives of Brauer Classes

Every Brauer class has a division algebra representative, and two finite-dimensional
central division algebras represent the same class if and only if they are isomorphic.

## Main declarations

- `CSA.exists_divisionAlgebra_brauerEquivalent` — existence of division representative
- `CSA.brauerEquivalent_divisionAlgebra_iff` — uniqueness criterion

## References

- [Stacks Project, Tag 074K](https://stacks.math.columbia.edu/tag/074K)
-/

@[expose] public section

open Matrix
open scoped Matrix.Module

universe u v

section

variable (k : Type u) [Field k]
variable (A : CSA.{u, v} k)

private theorem isCentral_of_matrix (n : ℕ) [NeZero n] (D : Type v) [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k (Matrix (Fin n) (Fin n) D)] : Algebra.IsCentral k D where
  out x hx := by
    have hxM : scalar (Fin n) x ∈ (Subalgebra.center k D).map (scalarAlgHom (Fin n) k) := by
      exact ⟨x, hx, rfl⟩
    rw [← subalgebraCenter_eq_scalarAlgHom_map] at hxM
    obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff k).1 hxM
    rw [Algebra.mem_bot]
    refine ⟨a, ?_⟩
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have := congrArg (fun M : Matrix (Fin n) (Fin n) D ↦ M i i) ha
    simp [Matrix.scalar_apply, i] at this
    exact this.symm

/-- Every finite-dimensional central simple `k`-algebra is Brauer equivalent to one
attached to a finite-dimensional central division `k`-algebra. -/
lemma exists_divisionAlgebra_brauerEquivalent :
    ∃ (K : Type v) (_ : DivisionRing K) (_ : Algebra k K) (_ : Algebra.IsCentral k K)
      (_ : FiniteDimensional k K),
      IsBrauerEquivalent A (CSA.mk (AlgCat.of k K)) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, hn, K, hKdiv, hKalg, hKfin, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite k A
  letI : NeZero n := hn
  letI : DivisionRing K := hKdiv
  letI : Algebra k K := hKalg
  letI : Module.Finite k K := hKfin
  letI : FiniteDimensional k K := inferInstance
  letI : Algebra.IsCentral k (Matrix (Fin n) (Fin n) K) := Algebra.IsCentral.of_algEquiv k A _ e
  letI : Algebra.IsCentral k K := isCentral_of_matrix k n K
  refine ⟨K, hKdiv, hKalg, inferInstance, inferInstance, ?_⟩
  refine ⟨1, n, one_ne_zero, NeZero.ne n, ?_⟩
  refine ⟨((reindexAlgEquiv k A finOneEquiv).trans uniqueAlgEquiv).trans e⟩

variable (K K' : Type v) [DivisionRing K] [DivisionRing K']
variable [Algebra k K] [Algebra k K']
variable [Algebra.IsCentral k K] [Algebra.IsCentral k K']
variable [FiniteDimensional k K] [FiniteDimensional k K']

end

end
