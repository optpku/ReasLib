module

public import ReasLib.Analysis.Optimization.GreedyLinearFeasibility

/-! This module exposes the canonical implementation at the source branch's import path.
The implementation is shared so that its definitions retain their original values.
-/

/-! The historical supremum-norm row formula is preserved here. It is not the Euclidean
projection algorithm: on the feasible row `(1,1) · x = 1` it cycles between zero
and one. For the norm-correct method and its convergence theorem, use
`EuclideanGreedyLinearFeasibility.iterate` and `iterate_tendsto_feasible`.
-/
