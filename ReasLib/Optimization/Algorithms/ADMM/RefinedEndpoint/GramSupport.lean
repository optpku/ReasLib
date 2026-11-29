module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramCacheSoundness

public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

set_option maxRecDepth 16384 in
/-- All 1024 first-block comparisons, including the origin, have positive cached lower numerators. -/
theorem cached_firstSupport_lower_pos : ∀ j : Fin 1024,
    0 < (cachedPairNumerator firstNormalNumerator (firstTarget j)).lower := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- All 1024 second-block comparisons have positive cached lower numerators. -/
theorem cached_secondSupport_lower_pos : ∀ j : Fin 1024,
    0 < (cachedPairNumerator secondNormalNumerator (secondTarget j)).lower := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The cached self-pairing numerator for the residual vector has a positive lower endpoint. -/
theorem cached_residualNorm_lower_pos :
    0 < (cachedPairNumerator residualVector residualVector).lower := by
  decide +kernel

/-- For every comparison code, including the origin, positivity of the first support lower
numerator transports from the checked cache to the faithful integer evaluator. -/
theorem firstSupport_lower_pos (j : Fin 1024) : 0 < (firstSupportNumerator j).lower := by
  unfold firstSupportNumerator
  rw [← cachedPairNumerator_eq_pairNumerator]
  exact cached_firstSupport_lower_pos j

/-- The second support lower numerator of the direct integer evaluator is positive for every
comparison code. -/
theorem secondSupport_lower_pos (j : Fin 1024) : 0 < (secondSupportNumerator j).lower := by
  unfold secondSupportNumerator
  rw [← cachedPairNumerator_eq_pairNumerator]
  exact cached_secondSupport_lower_pos j

/-- The direct integer numerator interval for the residual self-pairing has a positive lower
endpoint. -/
theorem residualNorm_lower_pos : 0 < residualNormNumerator.lower := by
  unfold residualNormNumerator
  rw [← cachedPairNumerator_eq_pairNumerator]
  exact cached_residualNorm_lower_pos

end ConsensusADMM.RefinedEndpoint.Certificate
