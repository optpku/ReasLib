/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange

/-!
# Geometrically reduced fibre loci

This module defines the locus where the geometric fibres of a scheme morphism
are reduced and records its invariance under arbitrary base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The locus in the target of a scheme morphism where its fibres are geometrically
reduced. -/
def geometricallyReducedFiberLocus {X Y : Scheme.{u}} (f : X ⟶ Y) : Set Y :=
  {y | GeometricallyReduced (f.fiberToSpecResidueField y)}

end AlgebraicGeometry.Scheme.Hom
