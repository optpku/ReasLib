/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineMorphism
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes
public import ReasLib.RingTheory.AdicCompletion.RigEtale

/-!
# Rig-étale morphisms of affine formal algebraic spaces

A morphism is rig-étale when it is induced by a rig-étale continuous homomorphism
of adic Noetherian topological rings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

namespace RigEtale

end RigEtale

end AlgebraicGeometry.AffineFormalAlgebraicSpace
