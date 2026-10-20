module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

private theorem coordinate_basis_eq_single {n : ℕ} (j : Fin n) :
    (fun i : Fin n => if j = i then (1 : ℝ) else 0) = Pi.single j 1 := by
  ext i
  simp [Pi.single_apply, eq_comm]

/-- Composing a differentiable map between finite real coordinate spaces with a curve
whose coordinates are differentiable yields a differentiable curve. Its derivative is the
Fréchet derivative applied to the velocity, equivalently the sum of the coordinate velocities
times the images of the coordinate basis vectors. -/
theorem differentiable_comp_coordinate_curve
    {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    let γ : ℝ → (Fin n → ℝ) := fun t j => x j t
    Differentiable ℝ (fun t => f (γ t)) ∧
      ∀ t : ℝ,
        deriv (fun s => f (γ s)) t = (fderiv ℝ f (γ t)) (deriv γ t) ∧
          (fderiv ℝ f (γ t)) (deriv γ t) =
            ∑ j : Fin n, (deriv (x j) t) •
              (fderiv ℝ f (γ t)) (Pi.single j (1 : ℝ)) := by
  dsimp only
  have hγ : Differentiable ℝ (fun t : ℝ => fun j : Fin n => x j t) :=
    differentiable_pi'' hx
  refine ⟨hf.comp hγ, ?_⟩
  intro t
  refine ⟨?_, ?_⟩
  · exact fderiv_comp_deriv t (hf _) (hγ t)
  · rw [deriv_pi (fun j => hx j t)]
    simpa only [coordinate_basis_eq_single] using
      (LinearMap.pi_apply_eq_sum_univ
        (fderiv ℝ f (fun j => x j t)).toLinearMap (fun j => deriv (x j) t))
