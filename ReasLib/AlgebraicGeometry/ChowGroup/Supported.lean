/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Cycles and Chow classes with specified closed support

This file defines cycle and Chow groups carried by the reduced closed subscheme associated to a
closed subset, together with restriction and ambient pushforward maps.
-/

@[expose] public section

open CategoryTheory Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry

namespace CycleGroup

end CycleGroup

namespace ChowGroup

namespace Supported

end Supported

end ChowGroup

end AlgebraicGeometry
