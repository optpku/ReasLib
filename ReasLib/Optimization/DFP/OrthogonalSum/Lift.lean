/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.OrthogonalSum

/-!
# Orthogonal-sum transport for DFP orbits and weak Wolfe conditions

This file packages the final transport layer needed by the finite-dimensional
orthogonal-sum construction.  The results are stated against the public APIs in
the generic Euclidean, gradient, DFP, and line-search modules, so downstream
proofs do not have to unfold the corresponding definitions.
-/
