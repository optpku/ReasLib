/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The first exterior power

The canonical isomorphism `Λ¹(M) ≅ M` is exposed in the inverse direction as the degree-one
generator map. This direction composes directly with homogeneous inclusions into total objects.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- The canonical isomorphism from a module to its first exterior power. -/
@[stacks 01CF "module as its first exterior power"]
noncomputable def degreeOneIso (M : ModuleCat.{max u v} R) :
    M ≅ M.exteriorPower 1 :=
  (_root_.exteriorPower.oneEquiv R M).toModuleIso.symm

/-- The canonical map from a module to its first exterior power. -/
noncomputable def degreeOne (M : ModuleCat.{max u v} R) :
    M ⟶ M.exteriorPower 1 :=
  (degreeOneIso M).hom

end ModuleCat.exteriorPower
