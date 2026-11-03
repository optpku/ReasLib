/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage

/-!
# Finite neighbourhoods in codimension at most one

A proper morphism of algebraic spaces into a locally Noetherian target is
finite over an open neighbourhood of a point of codimension at most one if
residue-field transcendence degrees vanish at the relevant codimension-zero
points, if it is quasi-finite at all codimension-zero points, or if its
quasi-finite locus is dense.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsFinite

end IsFinite

end AlgebraicGeometry.AlgebraicSpace
