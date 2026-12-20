/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WholeSpaceSobolev
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Poincare
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Holder.PublicEstimate
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.EllipticCoefficients
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevChainRule

namespace DifferentialGeometry.Sobolev.Euclidean

export DeGiorgi (HasWeakPartialDeriv HasWeakGrad HasWeakDiv)

export DeGiorgi (MemW1p MemW1pWitness MemW01p)

export DeGiorgi (sobolev_smooth sobolev_of_approx CGns)

export DeGiorgi (CPoincVal poincare_unitBall_W1p_public)

export DeGiorgi (sobolev_poincare_unitBall)

export DeGiorgi (holder_Moser_of_homogeneousWeakSolution)

export DeGiorgi (EllipticCoeff)

export DeGiorgi (IsHomogeneousWeakSolution IsSolution)

export DeGiorgi (sobolev_chain_rule_unitBall sobolev_chain_rule)

end DifferentialGeometry.Sobolev.Euclidean
