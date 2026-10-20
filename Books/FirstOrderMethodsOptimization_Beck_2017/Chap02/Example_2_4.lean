module
public import ReasLib.Topology.Hamming

open scoped BigOperators

universe u

#check (l0Indicator : ℝ → ℝ)

/- Example 2.4: the scalar nonzero indicator is the canonical indicator of the complement of
`{0}`. Its closed sublevel sets and finite-coordinate sum give lower semicontinuity of the
real-valued Hamming count. -/
#check (l0Indicator_eq_indicator_compl :
  l0Indicator = (({0} : Set ℝ)ᶜ.indicator fun _ ↦ (1 : ℝ)))

#check (l0Indicator_zero : l0Indicator 0 = 0)

#check (l0Indicator_of_ne_zero : ∀ {y : ℝ}, y ≠ 0 → l0Indicator y = 1)

#check (l0Indicator_eq_zero_iff : ∀ {y : ℝ}, l0Indicator y = 0 ↔ y = 0)

#check (l0Indicator_eq_one_iff : ∀ {y : ℝ}, l0Indicator y = 1 ↔ y ≠ 0)

#check (l0Indicator_sublevelSet_of_lt_zero :
  ∀ {a : ℝ}, a < 0 → l0Indicator ⁻¹' Set.Iic a = ∅)

#check (l0Indicator_sublevelSet_of_nonneg_of_lt_one :
  ∀ {a : ℝ}, 0 ≤ a → a < 1 → l0Indicator ⁻¹' Set.Iic a = ({0} : Set ℝ))

#check (l0Indicator_sublevelSet_of_one_le :
  ∀ {a : ℝ}, 1 ≤ a → l0Indicator ⁻¹' Set.Iic a = Set.univ)

#check (l0Indicator_isClosed_preimage_Iic :
  ∀ a : ℝ, IsClosed (l0Indicator ⁻¹' Set.Iic a))

#check (l0Indicator_lowerSemicontinuous : LowerSemicontinuous l0Indicator)

#check (hammingNorm_eq_sum_l0Indicator :
  ∀ {ι : Type u} [Fintype ι] (x : ι → ℝ),
    (hammingNorm x : ℝ) = ∑ i, l0Indicator (x i))

#check (hammingNorm_lowerSemicontinuous :
  ∀ {ι : Type u} [Fintype ι],
    LowerSemicontinuous (fun x : ι → ℝ ↦ (hammingNorm x : ℝ)))
