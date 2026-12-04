/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality

/-!
# Derived duality imports for Chern classes

This module re-exports the envelope descent imports for Chern classes of
complexes, including localized cap products, together with duality for
perfect complexes in the closed monoidal derived category. In this setting
the dual is the internal Hom into the tensor unit.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

open RingedSpace.ModuleDerived

namespace IsDefined

end IsDefined

end AlgebraicGeometry.ChernClass.Derived
