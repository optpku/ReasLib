/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import ReasLib.CategoryTheory.Functor.MorphismPreimage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms induced between associated module sheaves

This file records when a morphism between associated module sheaves comes from a morphism of
coefficient modules.  It also provides the canonical conjugated morphism after base change and
the corresponding open-local predicates.
-/

@[expose] public section

open CategoryTheory Filter TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated.Morphism

variable {X Y : RingedSpace.{u}} {R : Type u} [CommRing R]

namespace baseChangeMap

end baseChangeMap

namespace restrictedMap

end restrictedMap

namespace IsInduced

end IsInduced

namespace IsInducedOn

end IsInducedOn

namespace IsLocallyInducedAt

end IsLocallyInducedAt

end AlgebraicGeometry.RingedSpace.Module.Associated.Morphism
