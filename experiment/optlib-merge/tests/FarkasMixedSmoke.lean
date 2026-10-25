import ReasLib
import experiment.«optlib-merge».tests.FarkasMixedRecovery
noncomputable section
open Set Finset
open OptlibRecovery.FarkasMixed
-- Both source index sets can be empty, including zero-dimensional ambient space.
example (a b : ℕ → EuclideanSpace ℝ (Fin 0)) :
    ∃μ c, {z | ∃lam : (∅ : Finset ℕ) → ℝ, ∃mu : (∅ : Finset ℕ) → ℝ,
      (∀i, 0 ≤ mu i) ∧ z = ∑i, lam i • a i + ∑i, mu i • b i} =
      OptlibRecovery.Conic.cone μ c :=
  general_polyhedra_is_polyhedra_empty ∅ ∅ (by simp) a b

-- Overlapping source index sets are legal; the unrestricted coefficient need not be positive.
example {n : ℕ} (s : Finset ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsClosed {z | ∃lam : s → ℝ, ∃mu : s → ℝ, (∀i, 0 ≤ mu i) ∧
      z = ∑i, lam i • a i + ∑i, mu i • b i} :=
  general_polyhedra_is_closed

-- A negative free coefficient and a zero conic coefficient retain their original witness shapes.
example {n : ℕ} (a b : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃μ c, (-2 : ℝ) • a 0 ∈ OptlibRecovery.Conic.cone μ c := by
  obtain ⟨μ, c, he⟩ := general_polyhedra_is_polyhedra ({0} : Finset ℕ) {0} a b
  refine ⟨μ, c, ?_⟩
  rw [←he]
  exact ⟨fun _ => -2, fun _ => 0, by simp, by simp⟩
