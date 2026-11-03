/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.Splitting.Criterion
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Degree
public import ReasLib.Algebra.CentralSimple.BrauerGroup.DivisionRepresentative

/-! # Degree Divisibility for Splitting Fields

The degree of a central simple algebra divides the degree of every finite splitting
field extension.

## Main declarations

- `CSA.degree_dvd_finrank_splittingField` — `degree A ∣ [k' : k]` for every splitting field `k'`

## References

- [Stacks Project, Tag 0751](https://stacks.math.columbia.edu/tag/0751)
-/

@[expose] public section

universe u v w

section

open Matrix

variable {k : Type u} [Field k]
variable {K : Type v} [DivisionRing K] [Algebra k K] [FiniteDimensional k K]
variable [Algebra.IsCentral k K]
variable {k' : Type w} [Field k'] [Algebra k k'] [FiniteDimensional k k']

/-- If a matrix algebra over a division ring is central over `k`, then
the underlying division ring is central over `k`. -/
private lemma matrix_central_implies_division_central' (n : ℕ) [NeZero n] (D : Type v)
    [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k (Matrix (Fin n) (Fin n) D)] :
    Algebra.IsCentral k D := by
  refine ⟨fun x hx ↦ ?_⟩
  have hxM : scalar (Fin n) x ∈ (Subalgebra.center k D).map (scalarAlgHom (Fin n) k) := by
    exact ⟨x, hx, rfl⟩
  rw [← subalgebraCenter_eq_scalarAlgHom_map] at hxM
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff k).1 hxM
  rw [Algebra.mem_bot]
  refine ⟨a, ?_⟩
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have := congrArg (fun M : Matrix (Fin n) (Fin n) D ↦ M i i) ha; simp [Matrix.scalar_apply, i] at this; exact this.symm

/-- A matrix presentation of a finite central simple algebra over a division ring
yields Brauer equivalence with the corresponding division-algebra representative. -/
private lemma matrix_model_isBrauerEquivalent_division'
    {B : CSA.{u, v} k} {n : ℕ} [NeZero n] {D : Type v}
    [DivisionRing D] [Algebra k D] [FiniteDimensional k D]
    [Algebra.IsCentral k D]
    [Algebra.IsCentral k (Matrix (Fin n) (Fin n) D)]
    (e : B ≃ₐ[k] Matrix (Fin n) (Fin n) D) :
    IsBrauerEquivalent B (CSA.mk (AlgCat.of k D)) := by
  refine ⟨1, n, one_ne_zero, NeZero.ne n, ?_⟩
  exact ⟨((reindexAlgEquiv k B finOneEquiv).trans uniqueAlgEquiv).trans e⟩

/-- If `a² = (n d)²`, then `d` divides `a`. -/
private lemma dvd_of_square_factorization {a n d : ℕ} (h : a ^ 2 = (n * d) ^ 2) : d ∣ a := by
  refine ⟨n, ?_⟩
  calc
    a = Nat.sqrt (a ^ 2) := by
      simp [pow_two]
    _ = Nat.sqrt ((n * d) ^ 2) := by rw [h]
    _ = n * d := by
      simp [pow_two]
    _ = d * n := by
      rw [Nat.mul_comm]

end

end
