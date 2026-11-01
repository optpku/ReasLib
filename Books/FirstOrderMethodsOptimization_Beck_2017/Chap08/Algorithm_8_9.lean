module

public import ReasLib.Optimization.Algorithms.Feasibility.GreedyLinearFeasibility

#check (GreedyLinearFeasibility.normalizedRowResidual :
  ∀ {m n : ℕ}, (Fin m → Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → Fin m → ℝ)

/- Algorithm 8.9: the normalized absolute violation of an affine row. -/
#check (GreedyLinearFeasibility.normalizedRowResidual_eq :
  ∀ {m n : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m),
    GreedyLinearFeasibility.normalizedRowResidual a b x j =
      |dotProduct (a j) x - b j| / ‖a j‖)

#check (GreedyLinearFeasibility.iterate :
  ∀ {m n : ℕ}, (Fin m → Fin n → ℝ) → (Fin m → ℝ) →
    (ℕ → (Fin n → ℝ) → Fin m) → (Fin n → ℝ) → ℕ → (Fin n → ℝ))

#check (GreedyLinearFeasibility.IsAdmissible :
  ∀ {m n : ℕ}, (Fin m → Fin n → ℝ) → (Fin m → ℝ) →
    (ℕ → (Fin n → ℝ) → Fin m) → (Fin n → ℝ) → Prop)

#check (GreedyLinearFeasibility.iterate_zero :
  ∀ {m n : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ),
    GreedyLinearFeasibility.iterate a b i x0 0 = x0)

#check (GreedyLinearFeasibility.iterate_succ :
  ∀ {m n : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ) (k : ℕ),
    GreedyLinearFeasibility.iterate a b i x0 (k + 1) =
      if GreedyLinearFeasibility.normalizedRowResidual a b
          (GreedyLinearFeasibility.iterate a b i x0 k)
          (i k (GreedyLinearFeasibility.iterate a b i x0 k)) >
          ‖GreedyLinearFeasibility.iterate a b i x0 k -
            (GreedyLinearFeasibility.iterate a b i x0 k)⁺‖ then
        GreedyLinearFeasibility.iterate a b i x0 k -
          ((dotProduct (a (i k (GreedyLinearFeasibility.iterate a b i x0 k)))
              (GreedyLinearFeasibility.iterate a b i x0 k) -
              b (i k (GreedyLinearFeasibility.iterate a b i x0 k))) /
              ‖a (i k (GreedyLinearFeasibility.iterate a b i x0 k))‖ ^ (2 : ℕ)) •
            a (i k (GreedyLinearFeasibility.iterate a b i x0 k))
      else
        (GreedyLinearFeasibility.iterate a b i x0 k)⁺)

#check (GreedyLinearFeasibility.selected_row_maximizes :
  ∀ {m n : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ),
    GreedyLinearFeasibility.IsAdmissible a b i x0 → ∀ (k : ℕ) (j : Fin m),
      GreedyLinearFeasibility.normalizedRowResidual a b
          (GreedyLinearFeasibility.iterate a b i x0 k) j ≤
        GreedyLinearFeasibility.normalizedRowResidual a b
          (GreedyLinearFeasibility.iterate a b i x0 k)
          (i k (GreedyLinearFeasibility.iterate a b i x0 k)))
