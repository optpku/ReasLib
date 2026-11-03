/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineMorphism
public import ReasLib.RingTheory.AdicCompletion.RigSmooth

/-!
# Rig-smooth morphisms of affine formal algebraic spaces

A morphism of affine formal algebraic spaces corresponds to a rig-smooth map of
adic Noetherian topological rings when it is induced by a continuous
homomorphism `φ : A →+* B` that is rig-smooth as a homomorphism of adic
Noetherian topological rings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

namespace RigSmooth

end RigSmooth

end AlgebraicGeometry.AffineFormalAlgebraicSpace
