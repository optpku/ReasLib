module

public import ReasLib.Optimization.Algorithms.Feasibility.MaxRowResidualCoordinate

/- Algorithm 10.65: the Algorithm G1 iterate sequence starts at the prescribed initial
point `x^0 = x0`. -/
#check (MaxRowResidualCoordinate.iterate_zero :
  ∀ {n : ℕ} (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ)
    (Lf1 : Set.Ioi (0 : ℝ)) (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ),
    MaxRowResidualCoordinate.iterate A b Lf1 i x0 0 = x0)

/- Algorithm G1 generates its sequence by updating the selected coordinate with the
negative affine-row residual divided by the positive parameter `Lf1`. -/
#check (MaxRowResidualCoordinate.iterate :
  ∀ {n : ℕ}, (Fin n → (Fin n → ℝ)) → (Fin n → ℝ) → Set.Ioi (0 : ℝ) →
    (ℕ → (Fin n → ℝ) → Fin n) → (Fin n → ℝ) → ℕ → (Fin n → ℝ))

/- Admissibility requires the selected index to maximize the absolute affine-row
residual among all rows along the generated trajectory. -/
#check (MaxRowResidualCoordinate.IsAdmissible :
  ∀ {n : ℕ}, (Fin n → (Fin n → ℝ)) → (Fin n → ℝ) → Set.Ioi (0 : ℝ) →
    (ℕ → (Fin n → ℝ) → Fin n) → (Fin n → ℝ) → Prop)

/- One step of Algorithm G1 changes only the selected coordinate by its prescribed
residual displacement. -/
#check (MaxRowResidualCoordinate.iterate_succ :
  ∀ {n : ℕ} (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ)
    (Lf1 : Set.Ioi (0 : ℝ)) (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ) (k : ℕ),
    MaxRowResidualCoordinate.iterate A b Lf1 i x0 (k + 1) =
      MaxRowResidualCoordinate.iterate A b Lf1 i x0 k +
        Pi.single (i k (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k))
          (- (dotProduct (A (i k (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k)))
                (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k) +
              b (i k (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k))) / (Lf1 : ℝ)))

/- Under admissibility, the selected residual dominates every competing residual at
each iterate. -/
#check (MaxRowResidualCoordinate.selected_index_maximizes :
  ∀ {n : ℕ} (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ)
    (Lf1 : Set.Ioi (0 : ℝ)) (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ),
    MaxRowResidualCoordinate.IsAdmissible A b Lf1 i x0 → ∀ (k : ℕ) (j : Fin n),
      |dotProduct (A j) (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k) + b j| ≤
        |dotProduct (A (i k (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k)))
            (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k) +
          b (i k (MaxRowResidualCoordinate.iterate A b Lf1 i x0 k))|)
