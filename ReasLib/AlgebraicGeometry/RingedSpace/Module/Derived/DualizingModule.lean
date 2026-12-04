/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Dualizing

/-!
# Ingredients for dualizing modules on ringed spaces

This module re-exports coherent sheaves of modules and the cohomology sheaves of
derived modules, including the maps induced on cohomology by morphisms. It also
exposes the ingredients for dualizing complexes: pseudo-coherence, injective
amplitude, and functoriality of derived internal Hom.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

namespace IsDualizingModule

-- Local declaration justification (localized automation): companion constructor for a Prop
-- structure must be a `def` rather than a `theorem`.
set_option linter.defProp false

end IsDualizingModule

end AlgebraicGeometry.RingedSpace.ModuleDerived
