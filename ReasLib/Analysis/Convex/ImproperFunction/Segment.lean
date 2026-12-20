/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
import ReasLib.Data.EReal.PositiveScaling

/-!
# Negative infinity along a convex function's segment

If an extended-real convex function is finite at one endpoint of a segment
and takes the value `−∞` at the other, it takes the value `−∞` everywhere
on the segment at a positive distance from the finite endpoint.
`ERealConvex.eq_bot_on_short_ray` proves this using monotonicity of the
directional secant quotients.
-/

public section

/-- If a convex extended-real function is finite at the base and takes the value `⊥` at the
end of a ray segment, it also takes the value `⊥` at every positive step up to that endpoint. -/
theorem ERealConvex.eq_bot_on_short_ray
    {k : ℕ}
    {g : (Fin k → ℝ) → EReal} {c d : Fin k → ℝ} {t : ℝ}
    (hConv : ConvexFunction g)
    (hcFinite : g c ≠ (⊤ : EReal) ∧ g c ≠ (⊥ : EReal))
    (ht : 0 < t) (ht_le_one : t ≤ 1)
    (hEndBot : g (c + d) = (⊥ : EReal)) :
    g (c + t • d) = (⊥ : EReal) := by
  classical
  have hmono :
      MonotoneOn (directionalDifferenceQuotientAt g c d) (Set.Ioi (0 : ℝ)) :=
    directionalDifferenceQuotientAt_monotoneOn g hConv c d hcFinite
  have hquotOne :
      directionalDifferenceQuotientAt g c d 1 = (⊥ : EReal) := by
    -- At `t = 1`, the quotient numerator already has the terminal `⊥` value.
    simp [directionalDifferenceQuotientAt, hEndBot, div_eq_mul_inv]
  have hquotLe :
      directionalDifferenceQuotientAt g c d t ≤
        directionalDifferenceQuotientAt g c d 1 :=
    hmono ht (by simpa using zero_lt_one) ht_le_one
  have hquotT :
      directionalDifferenceQuotientAt g c d t = (⊥ : EReal) := by
    -- Monotonicity forces every earlier positive quotient to coincide with the terminal `⊥`.
    refine le_antisymm ?_ ?_
    · exact le_trans hquotLe (by rw [hquotOne])
    · exact (bot_le : (⊥ : EReal) ≤ directionalDifferenceQuotientAt g c d t)
  have hsub :
      g (c + t • d) - g c = (⊥ : EReal) := by
    -- Multiply the quotient identity back by the positive scalar `t`.
    have hmul :
        (((t : ℝ) : EReal) * directionalDifferenceQuotientAt g c d t) = (⊥ : EReal) := by
      rw [hquotT]
      simp [EReal.coe_mul_bot_of_pos ht]
    have hmul' :
        (((t : ℝ) : EReal) * ((((t⁻¹ : ℝ) : EReal) * (g (c + t • d) - g c)))) = (⊥ : EReal) := by
      simpa [directionalDifferenceQuotientAt, div_eq_mul_inv, EReal.coe_inv,
        mul_assoc, mul_left_comm, mul_comm] using hmul
    calc
      g (c + t • d) - g c =
          (((t : ℝ) : EReal) * ((((t⁻¹ : ℝ) : EReal) * (g (c + t • d) - g c)))) := by
            symm
            exact EReal.coe_mul_coe_inv_mul_cancel_of_pos ht _
      _ = (⊥ : EReal) := hmul'
  by_cases htop : g (c + t • d) = (⊤ : EReal)
  · -- A `⊤` value cannot produce the `⊥` numerator against a finite base value.
    have : False := by
      rw [htop, EReal.top_sub hcFinite.1] at hsub
      simpa using hsub
    exact this.elim
  · by_cases hbot : g (c + t • d) = (⊥ : EReal)
    · exact hbot
    · -- Any remaining finite value also contradicts the `⊥` numerator.
      lift g (c + t • d) to ℝ using ⟨htop, hbot⟩ with rt hrt
      lift g c to ℝ using hcFinite with rc hrc
      have : (((rt - rc : ℝ)) : EReal) = (⊥ : EReal) := by
        simpa [hrt, hrc] using hsub
      exact (EReal.coe_ne_bot (rt - rc) this).elim
