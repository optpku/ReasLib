import ReasLib.Analysis.Convex.FarkasMixed
import Mathlib.Analysis.InnerProductSpace.Dual
import experiment.«optlib-merge».tests.FarkasMixedRecovery
noncomputable section
open Finset InnerProductSpace
namespace OptlibRecovery.FarkasFinal
variable {τ σ : Finset ℕ} {n : ℕ} {a b : ℕ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)}

theorem Farkas :
    (∃lam : τ → ℝ, ∃mu : σ → ℝ, (∀i, 0 ≤ mu i) ∧
      c = ∑i, lam i • a i + ∑i, mu i • b i) ↔
    ¬∃z : EuclideanSpace ℝ (Fin n), (∀i ∈ τ, inner ℝ (a i) z = 0) ∧
      (∀i ∈ σ, 0 ≤ inner ℝ (b i) z) ∧ inner ℝ c z < 0 := by
  rw [farkas_lemma_mixed (fun i : τ => a i) (fun i : σ => b i) c]
  apply not_congr
  constructor
  · rintro ⟨φ, ha, hb, hc⟩
    let z := (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
    have hz (x : EuclideanSpace ℝ (Fin n)) : inner ℝ x z = φ x := by
      rw [real_inner_comm]
      exact congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) => f x)
        ((toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply φ)
    exact ⟨z, fun i hi => by rw [hz]; exact ha ⟨i, hi⟩,
      fun i hi => by rw [hz]; exact hb ⟨i, hi⟩, by rwa [hz]⟩
  · rintro ⟨z, ha, hb, hc⟩
    refine ⟨toDual ℝ (EuclideanSpace ℝ (Fin n)) z, ?_, ?_, ?_⟩
    · intro i
      simpa only [toDual_apply_apply, real_inner_comm] using ha i i.property
    · intro i
      simpa only [toDual_apply_apply, real_inner_comm] using hb i i.property
    · simpa only [toDual_apply_apply, real_inner_comm] using hc
end OptlibRecovery.FarkasFinal
