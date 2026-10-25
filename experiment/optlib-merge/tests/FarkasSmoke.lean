import ReasLib
import experiment.«optlib-merge».tests.FarkasRecovery
noncomputable section
open Finset InnerProductSpace

-- An unrestricted negative coefficient is a valid primal certificate.
example : ¬∃φ : StrongDual ℝ ℝ, (∀_ : Unit, φ 1 = 0) ∧
    (∀_ : Unit, 0 ≤ φ 0) ∧ φ (-2) < 0 := by
  apply (farkas_lemma_mixed (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (0 : ℝ)) (-2)).mp
  exact ⟨fun _ => -2, fun _ => 0, by simp, by simp⟩

-- With only the generator +1, -1 is infeasible; the identity functional is the strict certificate.
example : ¬∃lam : Empty → ℝ, ∃mu : Unit → ℝ, (∀i, 0 ≤ mu i) ∧
    (-1 : ℝ) = ∑i, lam i • (0 : ℝ) + ∑i, mu i • (1 : ℝ) := by
  intro h
  have hn := (farkas_lemma_mixed (fun _ : Empty => (0 : ℝ))
    (fun _ : Unit => (1 : ℝ)) (-1)).mp h
  exact hn ⟨ContinuousLinearMap.id ℝ ℝ, by simp, by simp, by simp⟩

-- Both families empty: zero remains feasible; no nonempty-family assumption is hidden.
example {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E] :
    ¬∃φ : StrongDual ℝ E, (∀i : Empty, φ ((Empty.elim i) : E) = 0) ∧
      (∀i : Empty, 0 ≤ φ ((Empty.elim i) : E)) ∧ φ 0 < 0 := by
  apply (farkas_lemma_mixed (fun i : Empty => (Empty.elim i : E))
    (fun i : Empty => (Empty.elim i : E)) 0).mp
  exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩

-- Constrained-optimization consumers extend active multipliers by zero outside the active set.
example {n : ℕ} (τ σ : Finset ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    (hn : ¬∃z, (∀i ∈ τ, inner ℝ (a i) z = 0) ∧
      (∀i ∈ σ, 0 ≤ inner ℝ (b i) z) ∧ inner ℝ c z < 0) :
    ∃lam : τ → ℝ, ∃mu : ℕ → ℝ, (∀i, 0 ≤ mu i) ∧
      (∀i ∉ σ, mu i = 0) ∧ c = ∑i, lam i • a i + ∑i : σ, mu i • b i := by
  classical
  obtain ⟨lam, mu, hm, hc⟩ := OptlibRecovery.FarkasFinal.Farkas.mpr hn
  refine ⟨lam, fun i => if hi : i ∈ σ then mu ⟨i, hi⟩ else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hm ⟨i, hi⟩
    · exact le_rfl
  · intro i hi
    simp only [dif_neg hi]
  · simpa only [dif_pos (Subtype.property _)] using hc
