/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.Convergence
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalAffineCertificate
import ReasLib.Optimization.Algorithms.ADMM.ImageConvergence
import ReasLib.Optimization.Algorithms.ADMM.Period48.Endpoint
import Mathlib.Tactic.NormNum

/-!
# A lower bound on the uniform convergence endpoint for ADMM

An affine finite-memory certificate gives uniform convergence of exact
two-block ADMM for positive multiplier step sizes up to and including
`377 / 200 + 1 / 100000000`. This puts the uniform convergence endpoint
strictly above `377 / 200`.
-/

public section

namespace ADMM

open FiniteMemory.Reconstruction.EndpointLower

/-- Exact two-block ADMM converges uniformly for positive relaxation parameters up to
the affine-certificate endpoint `gamma = 377/200 + 1/100000000`, inclusive. -/
theorem uniformConvergenceAt_of_le_affineGamma {t : ℝ} (ht : 0 < t)
    (hUpper : t ≤ gamma) : UniformConvergenceAt t := by
  by_cases hOld : t ≤ (377 : ℝ) / 200
  · exact uniformConvergenceAt_of_le_377_div_200 ht hOld
  · exact uniformConvergenceAt_of_certificate
      (affineExtensionCertificate t (le_of_not_ge hOld) hUpper)

/-- The affine-certificate endpoint `gamma` is a lower bound for the supremum of
positive initial intervals of uniform ADMM convergence. -/
theorem affineGamma_le_uniformConvergenceEndpoint : gamma ≤ uniformConvergenceEndpoint := by
  exact le_uniformConvergenceEndpoint_of_prefix (by norm_num [gamma])
    (fun t ht hUpper ↦ uniformConvergenceAt_of_le_affineGamma ht hUpper.le)
    prefix_bddAbove_and_endpoint_lt_criticalFactor.1

/-- The affine certificate family gives a uniform-convergence endpoint strictly above
`377/200` for exact two-block ADMM. -/
theorem uniformConvergenceEndpoint_gt_377_div_200 :
    (377 : ℝ) / 200 < uniformConvergenceEndpoint := by
  have hgap : (377 : ℝ) / 200 < gamma := by norm_num [gamma]
  exact hgap.trans_le affineGamma_le_uniformConvergenceEndpoint

end ADMM
