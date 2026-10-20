module

public import ReasLib.Analysis.Convex.StdSimplex

section

variable {n : ℕ}
variable {xStar g : Fin n → ℝ}

#check (IsStdSimplexMultiplier : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Prop)

#check (IsStdSimplexMultiplier.eq_of_pos :
  ∀ {μ : ℝ}, IsStdSimplexMultiplier xStar g μ →
    ∀ i : Fin n, 0 < xStar i → g i = μ)

#check (IsStdSimplexMultiplier.le_of_eq_zero :
  ∀ {μ : ℝ}, IsStdSimplexMultiplier xStar g μ →
    ∀ i : Fin n, xStar i = 0 → μ ≤ g i)

#check (exists_pos_of_mem_stdSimplex :
  xStar ∈ stdSimplex ℝ (Fin n) → ∃ i : Fin n, 0 < xStar i)

#check (shiftMass_mem_stdSimplex :
  xStar ∈ stdSimplex ℝ (Fin n) → ∀ i j : Fin n, ∀ {ε : ℝ},
    0 ≤ ε → ε ≤ xStar i →
      xStar + ε • (Pi.single j 1 - Pi.single i 1) ∈ stdSimplex ℝ (Fin n))

#check (neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier :
  xStar ∈ stdSimplex ℝ (Fin n) →
    (-dotProductEquiv ℝ (Fin n) g ∈ normal_cone (stdSimplex ℝ (Fin n)) xStar ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ))

/- Proposition 3.34: at a feasible standard-simplex point, nonnegativity of the dot product on
all feasible displacements is equivalent to a scalar multiplier equal to the coordinate vector
on positive coordinates and bounded above by the coordinate vector on zero coordinates. -/
#check (dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier :
  xStar ∈ stdSimplex ℝ (Fin n) →
    ((∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ dotProduct g (x - xStar)) ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ))

end
