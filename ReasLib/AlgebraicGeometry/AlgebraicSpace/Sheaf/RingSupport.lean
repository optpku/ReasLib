/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.ConcreteHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Constructible

/-!
# Support of ring sheaves on algebraic spaces

The support is the locus of nonzero geometric stalks. Geometric stalks are formed by
ring inverse image along the geometric point, followed by sections over its source spectrum.
The support is closed in the canonical topology on algebraic-space points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
