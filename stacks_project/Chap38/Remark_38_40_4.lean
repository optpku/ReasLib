/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.CohomologyTorDimension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Remark 38.40.4 (1): in a bounded finite-locally-free representative of `E`, every
differential image and every cycle object is finite locally free when all cohomology sheaves
of `E` are perfect of Tor dimension at most one. -/

/- Remark 38.40.4 (2): the canonical upper truncations of the representative and the
quotients of adjacent truncations are bounded complexes of finite locally free modules. -/

/- Remark 38.40.4 (3): the cokernel sequence of adjacent upper truncations is short exact,
and its quotient represents the degree-`k` cohomology of `E` placed in degree `k`. -/

