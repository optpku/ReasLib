module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_37
public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
public import ReasLib.Analysis.Normed.Dual
public import ReasLib.Analysis.Normed.Lp.WeightedDual

open scoped BigOperators

@[expose] public section

noncomputable section

universe u

section

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/- Proposition 1.11 -/
#check (piDualPairing :
    (∀ i, Module.Dual ℝ (E i)) → Module.Dual ℝ (∀ i, E i))

/- Proposition 1.11 -/
#check (piDualPairing_apply :
    ∀ (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i),
      piDualPairing v u = ∑ i, v i (u i))

/-- The underlying real-valued weight carried by a strictly positive weight family. -/
abbrev positiveWeight (ω : ι → Set.Ioi (0 : ℝ)) (i : ι) : ℝ := ω i

omit [Fintype ι] in
/-- Each `positiveWeight ω i` is strictly positive. -/
theorem positiveWeight_pos (ω : ι → Set.Ioi (0 : ℝ)) (i : ι) :
    0 < positiveWeight ω i :=
  (ω i).2

/- Proposition 1.11 -/
#check (compositeWeightedL2PiLpPairing :
    (ι → Set.Ioi (0 : ℝ)) → (∀ i, Module.Dual ℝ (E i)) →
      Module.Dual ℝ (PiLp (2 : ENNReal) E))

/- Proposition 1.11 -/
#check (compositeWeightedL2PiLpPairing_apply :
    ∀ (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i))
      (x : PiLp (2 : ENNReal) E),
      compositeWeightedL2PiLpPairing ω v x =
        ∑ i, (Real.sqrt (positiveWeight ω i))⁻¹ * v i (x i))

/-- The `PiLp` pairing agrees with the coordinatewise pairing after the canonical weighted bridge
from `∏ i, E i` to `PiLp (2 : ENNReal) E`. -/
@[simp] theorem compositeWeightedL2PiLpPairing_apply_bridge
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i) :
    compositeWeightedL2PiLpPairing ω v (compositeWeightedL2LinearEquivToPiLp ω u) =
      piDualPairing v u := by
  rw [compositeWeightedL2PiLpPairing_apply, piDualPairing_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : Real.sqrt (positiveWeight ω i) ≠ 0 := (Real.sqrt_pos.2 (positiveWeight_pos ω i)).ne'
  simp [compositeWeightedL2LinearEquivToPiLp, PiLp.toLp_apply, map_smul, hs]

/-- The source-facing weighted-unit-ball supremum is the unit-ball realization of the dual norm of
`compositeWeightedL2PiLpPairing ω v` on the canonical owner `PiLp (2 : ENNReal) E`. -/
theorem unit_piDualPairing_sSup_eq_dualNorm_compositeWeightedL2PiLpPairing
    [FiniteDimensional ℝ (PiLp (2 : ENNReal) E)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    sSup ((fun u : ∀ i, E i ↦ |piDualPairing v u|) ''
      {u | compositeWeightedL2Norm ω u ≤ 1}) =
      dualNorm (compositeWeightedL2PiLpPairing ω v) := by
  simpa only [compositeWeightedL2Norm_def] using
    PiLp.sSup_piDualPairing_weightedUnitBall_eq_dualNorm ω v

end

section

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/- Proposition 1.11 -/
#check (dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq :
    [∀ i, FiniteDimensional ℝ (E i)] →
    ∀ (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)),
      dualNorm (compositeWeightedL2PiLpPairing ω v) =
        √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ)))

-- Proof sketch: combine the weighted product supremum characterization with the owner-level
-- inverse-weighted dual-norm formula.
/-- Proposition 1.11: the supremum of the coordinatewise pairing over the weighted `l_2` unit ball
is the square root of the inverse-weighted sum of the squared factor dual norms. -/
theorem unit_piDualPairing_sSup_eq_sqrt_sum_invWeight_mul_sq
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    sSup ((fun u : ∀ i, E i ↦ |piDualPairing v u|) ''
      {u | compositeWeightedL2Norm ω u ≤ 1}) =
      √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
  rw [unit_piDualPairing_sSup_eq_dualNorm_compositeWeightedL2PiLpPairing,
    dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq]

end
