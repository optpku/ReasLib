/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Inclusion

/-!
# Inclusions of closed subspaces of algebraic spaces

A comparison of quasi-coherent ideal sheaves `I ≤ J` induces a morphism
`subscheme J ⟶ subscheme I` of the corresponding closed subspaces, compatible
with the inclusions into the ambient algebraic space.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
