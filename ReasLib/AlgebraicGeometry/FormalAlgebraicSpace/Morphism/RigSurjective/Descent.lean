/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigSmooth
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigSurjective

/-!
# Rig-smooth, rig-étale, and rig-surjective morphisms

This module re-exports the rig-smooth, rig-étale, and rig-surjective morphism theories
for locally Noetherian formal algebraic spaces. For morphisms locally of finite type,
rig-surjectivity is the lifting property for adic test maps from formal spectra of
complete discrete valuation rings, allowing an extension of the test ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FormalAlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.RigSmooth

end AlgebraicGeometry.FormalAlgebraicSpace.RigSmooth

namespace AlgebraicGeometry.FormalAlgebraicSpace.RigEtale

end AlgebraicGeometry.FormalAlgebraicSpace.RigEtale
