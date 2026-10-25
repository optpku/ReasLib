import experiment.«optlib-merge».tests.FarkasAuxRecovery
import Mathlib.RingTheory.Finiteness.Basic
noncomputable section
open Finset Set
namespace OptlibRecovery.FarkasMixed
open OptlibRecovery.Conic OptlibRecovery.ClosedCone

private lemma mixed_coefficients_eq_sup {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup E] [Module ℝ E] (a : ι → E) (b : κ → E) :
    {z | ∃lam : ι → ℝ, ∃mu : κ → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} =
    (((Submodule.span ℝ (Set.range a)).restrictScalars {r : ℝ // 0 ≤ r} ⊔
      PointedCone.hull ℝ (Set.range b) : PointedCone ℝ E) : Set E) := by
  ext z
  change _ ↔ z ∈ ((Submodule.span ℝ (Set.range a)).restrictScalars {r : ℝ // 0 ≤ r} ⊔
    Submodule.span {r : ℝ // 0 ≤ r} (Set.range b))
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨lam, mu, hm, rfl⟩
    refine ⟨∑i, lam i • a i, ?_, ∑i, mu i • b i, ?_, rfl⟩
    · change (∑i, lam i • a i) ∈ Submodule.span ℝ (Set.range a)
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨lam, rfl⟩
    · change (∑i, mu i • b i) ∈ Submodule.span {r : ℝ // 0 ≤ r} (Set.range b)
      exact (Submodule.mem_span_range_iff_exists_fun {r : ℝ // 0 ≤ r}).mpr
        ⟨fun i => (⟨mu i, hm i⟩ : {r : ℝ // 0 ≤ r}), rfl⟩
  · rintro ⟨u, hu, v, hv, he⟩
    change u ∈ Submodule.span ℝ (Set.range a) at hu
    change v ∈ Submodule.span {r : ℝ // 0 ≤ r} (Set.range b) at hv
    obtain ⟨lam, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    obtain ⟨mu, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun {r : ℝ // 0 ≤ r}).mp hv
    exact ⟨lam, fun i => (mu i : ℝ), fun i => (mu i).property, he.symm⟩

variable {n : ℕ}
lemma general_polyhedra_is_polyhedra (τ σ : Finset ℕ) :
    ∀a : ℕ → EuclideanSpace ℝ (Fin n), ∀b : ℕ → EuclideanSpace ℝ (Fin n),
    ∃μ c, {z | ∃lam : τ → ℝ, ∃mu : σ → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} = cone μ c := by
  intro a b
  let A := Submodule.span ℝ (Set.range (fun i : τ => a i))
  let B := PointedCone.hull ℝ (Set.range (fun i : σ => b i))
  let S : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := A.restrictScalars {r : ℝ // 0 ≤ r} ⊔ B
  have hA : A.FG := Submodule.fg_span (Set.finite_range _)
  have hB : B.FG := Submodule.fg_span (Set.finite_range _)
  have hS : S.FG := (hA.restrictScalars (R := {r : ℝ // 0 ≤ r})).sup hB
  obtain ⟨N, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hS
  let μ := Finset.range N
  let c : ℕ → EuclideanSpace ℝ (Fin n) := fun j => if hj : j < N then v ⟨j, hj⟩ else 0
  have hi : c '' (μ : Set ℕ) = Set.range v := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjn : j < N := Finset.mem_range.mp hj
      exact ⟨⟨j, hjn⟩, by simp only [c, dif_pos hjn]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, Finset.mem_range.mpr j.isLt, by simp only [c, dif_pos j.isLt]⟩
  refine ⟨μ, c, ?_⟩
  rw [mixed_coefficients_eq_sup, cone_eq_hull, hi]
  change (S : Set (EuclideanSpace ℝ (Fin n))) =
    (Submodule.span {r : ℝ // 0 ≤ r} (Set.range v) : Set (EuclideanSpace ℝ (Fin n)))
  exact congrArg SetLike.coe hv.symm

-- Both original case assumptions are kept although the canonical FG proof covers all cases.
set_option linter.unusedVariables false in
lemma general_polyhedra_is_polyhedra_empty (τ σ : Finset ℕ) (he : ¬(τ ∪ σ).Nonempty) :
    ∀a : ℕ → EuclideanSpace ℝ (Fin n), ∀b : ℕ → EuclideanSpace ℝ (Fin n),
    ∃μ c, {z | ∃lam : τ → ℝ, ∃mu : σ → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} = cone μ c :=
  general_polyhedra_is_polyhedra τ σ

set_option linter.unusedVariables false in
lemma general_polyhedra_is_polyhedra_ne (τ σ : Finset ℕ) (he : (τ ∪ σ).Nonempty) :
    ∀a : ℕ → EuclideanSpace ℝ (Fin n), ∀b : ℕ → EuclideanSpace ℝ (Fin n),
    ∃μ c, {z | ∃lam : τ → ℝ, ∃mu : σ → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} = cone μ c :=
  general_polyhedra_is_polyhedra τ σ

lemma general_polyhedra_is_closed {τ σ : Finset ℕ}
    {a b : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsClosed {z | ∃lam : τ → ℝ, ∃mu : σ → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} := by
  obtain ⟨μ, c, he⟩ := general_polyhedra_is_polyhedra τ σ a b
  rw [he]
  exact closed_conic μ c
end OptlibRecovery.FarkasMixed
