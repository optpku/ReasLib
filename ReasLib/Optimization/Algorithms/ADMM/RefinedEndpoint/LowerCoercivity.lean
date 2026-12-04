module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Coercivity
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.RefinedEndpointWeights
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.Quotient
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.QuotientNormalization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentDivision

@[expose] public section

namespace ADMM.RefinedEndpoint

open UnitCircle

/-- The fixed refined lag weights and exact rational margin certify unit-circle coercivity
on a closed interval from the classical factor to a positive extension of the refined
lower test factor, with the extended endpoint still strictly below two. -/
def HasLowerCoercivityCertificate : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ lower + δ < 2 ∧
    ∀ γ : ℝ, (377 : ℝ) / 200 ≤ γ → γ ≤ lower + δ →
      HasCoercivityBound paperWeights γ (Data.kappa : ℝ)

open UnitCircle.LowerCertificate UnitCircle.LowerCertificate.Division

/-- Strict positivity of the shared first minor and both endpoint determinants
on the complex unit circle gives coercivity with the exact common margin
`Data.kappa`, including zero frequency. The bound holds on a closed interval
from the classical factor through a positive extension of the refined lower
factor, with the extended endpoint strictly below two. -/
theorem hasLowerCoercivityCertificate_of_minors
    (hA : ∀ z : ℂ, ‖z‖ = 1 →
      0 < (evaluateLaurent startDiagonalQuotient z).re - (ADMM.RefinedEndpoint.Data.kappa : ℝ))
    (hStart : ∀ z : ℂ, ‖z‖ = 1 →
      0 < ((evaluateLaurent startDiagonalQuotient z).re - (ADMM.RefinedEndpoint.Data.kappa : ℝ)) *
        ((evaluateLaurent startSecondQuotient z).re - (ADMM.RefinedEndpoint.Data.kappa : ℝ)) -
          Complex.normSq (evaluateLaurent startCrossQuotient z))
    (hLower : ∀ z : ℂ, ‖z‖ = 1 →
      0 < ((evaluateLaurent startDiagonalQuotient z).re - (ADMM.RefinedEndpoint.Data.kappa : ℝ)) *
        ((evaluateLaurent lowerSecondQuotient z).re - (ADMM.RefinedEndpoint.Data.kappa : ℝ)) -
          Complex.normSq (evaluateLaurent lowerCrossQuotient z)) :
    HasLowerCoercivityCertificate := by
  apply interval_coercivity_of_endpoint_quotients paperWeights
    (ADMM.RefinedEndpoint.Data.kappa : ℝ) ((377 : ℝ) / 200) ADMM.RefinedEndpoint.lower 2
    ADMM.RefinedEndpoint.classical_bound_lt_lower
    (ADMM.RefinedEndpoint.lower_lt_upper.trans ADMM.RefinedEndpoint.upper_lt_two)
    (evaluateLaurent startDiagonalQuotient) (evaluateLaurent startSecondQuotient)
    (evaluateLaurent startCrossQuotient) (evaluateLaurent startDiagonalQuotient)
    (evaluateLaurent lowerSecondQuotient) (evaluateLaurent lowerCrossQuotient)
  · exact evaluateLaurent_continuous_circle _
  · exact evaluateLaurent_continuous_circle _
  · exact evaluateLaurent_continuous_circle _
  · exact evaluateLaurent_continuous_circle _
  · exact evaluateLaurent_continuous_circle _
  · exact evaluateLaurent_continuous_circle _
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · simpa using diagonal_entry_division (377 / 200) hz
    · simpa using start_second_entry_division hz
    · simpa using start_cross_entry_division hz
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · simpa [ADMM.RefinedEndpoint.lower] using diagonal_entry_division (75475298801 / 40000000000) hz
    · simpa [ADMM.RefinedEndpoint.lower] using lower_second_entry_division hz
    · simpa [ADMM.RefinedEndpoint.lower] using lower_cross_entry_division hz
  · exact hA
  · exact hStart
  · exact hA
  · exact hLower

end ADMM.RefinedEndpoint
