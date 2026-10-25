module

public import ReasLib.Analysis.Convex.QuadraticOverLinear

@[expose] public section

public noncomputable section

@[inherit_doc] notation "φ" => quadratic_over_linear

#check (quadratic_over_linear : ℝ × ℝ → EReal)

/- Definition 6.11: evaluating the quadratic-over-linear function gives its piecewise formula. -/
#check (quadratic_over_linear_apply : ∀ (s t : ℝ),
    φ (s, t) =
      if 0 < t then
        ((s ^ (2 : ℕ) / t : ℝ) : EReal)
      else if s = 0 ∧ t = 0 then
        0
      else
        ⊤)

#check (quadratic_over_linear_def :
    (φ : ℝ × ℝ → EReal) =
      fun p ↦
        if 0 < p.2 then
          ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
        else if p.1 = 0 ∧ p.2 = 0 then
          0
        else
          ⊤)

#check (quadratic_over_linear_of_pos : ∀ {s t : ℝ}, 0 < t →
    φ (s, t) = ((s ^ (2 : ℕ) / t : ℝ) : EReal))

#check (quadratic_over_linear_zero_zero : φ (0, 0) = 0)

#check (quadratic_over_linear_of_nonpos_of_ne_origin : ∀ {s t : ℝ}, t ≤ 0 →
    (s, t) ≠ (0, 0) → φ (s, t) = ⊤)
