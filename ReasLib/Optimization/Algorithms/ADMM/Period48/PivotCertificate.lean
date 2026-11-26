module

public import ReasLib.Optimization.Algorithms.ADMM.Period48.FractionFree
public import ReasLib.Optimization.Algorithms.ADMM.Period48.PivotData

@[expose] public section

namespace ConsensusADMM.Period48.FractionFree

-- Rewrite to the proved scalar-keyed recurrence before proof-producing evaluation.
-- Its explicit stage and coordinate arguments keep memoization keys small.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
set_option cbv.maxSteps 100000000 in
/-- The first forty-eight pivots of fraction-free elimination starting at index zero
on `j0 = 2K - I₉₆` agree in order with the first forty-eight entries of `pivotTable`. -/
lemma pivotsFirstHalf_eq : (runFromAt 0 j0 48).2 = (List.ofFn pivotTable).take 48 := by
  -- A closed equation between computable integer lists: proof-producing
  -- call-by-value evaluation shares repeated entries of the elimination.
  rw [← keyedPivots_eq_runFromAt]
  decide_cbv

end ConsensusADMM.Period48.FractionFree
