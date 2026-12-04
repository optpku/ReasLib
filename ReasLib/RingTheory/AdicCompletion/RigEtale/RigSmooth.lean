/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.RingTheory.AdicCompletion.RigSmooth

/-!
# Rig-étale and rig-smooth maps

This module re-exports the rig-étale and rig-smooth conditions for
topologically finite type algebras over adic pairs and for continuous
homomorphisms. The rig-étale condition uses annihilation by a power of the
ideal of definition on completed naive cotangent homology in degrees zero
and one. The rig-smooth condition uses annihilation on the first
`Ext` group out of the completed naive cotangent complex with coefficients
in every module.
-/

@[expose] public section

universe u

namespace Algebra.RigEtale

end Algebra.RigEtale
