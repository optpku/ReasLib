/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Affine
public import ReasLib.AlgebraicGeometry.Noetherian.Topology
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal

/-!
# Dimension at generic points of open complements

Dimension bounds for local rings at generic points of the complement of an open subscheme
whose inclusion is affine.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.OpenComplement

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.OpenComplement
