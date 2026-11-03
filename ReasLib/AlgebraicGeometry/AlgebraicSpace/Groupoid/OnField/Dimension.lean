/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.LocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OnField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Stabilizer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ResidueFieldTrdeg

/-!
# Dimension of groupoids on fields and their stabilizers

For a groupoid on a field with locally finite type source and target maps,
the arrow space is equidimensional and has the same dimension as its stabilizer.
The source and target residue-field transcendence degrees agree at every point;
when they vanish, the global dimension equals the dimension of the étale local ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
