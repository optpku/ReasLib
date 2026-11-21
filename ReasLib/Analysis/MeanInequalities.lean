module

public import Mathlib.Analysis.MeanInequalities

namespace Real

/-- Young's inequality for nonnegative real bases `x` and `y` when the real exponents
satisfy `1 < p` and the reciprocal identity `p⁻¹ + q⁻¹ = 1`. -/
public theorem young_inequality_of_inv_add_inv_eq_one {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) :
    x * y ≤ x ^ p / p + y ^ q / q :=
  Real.young_inequality_of_nonneg hx hy (Real.holderConjugate_iff.mpr ⟨hp, hpq⟩)

end Real
