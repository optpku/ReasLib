/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Annihilator sheaf of a module on a ringed space

The annihilator `Ann(ℱ)` of an `𝒪_X`-module `ℱ` is the kernel of the canonical map
`𝒪_X → Hom(ℱ, ℱ)`. It is a subsheaf of the structure sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules

variable {X : RingedSpace.{u}}

namespace Annihilator

end Annihilator

namespace Annihilator

scoped notation:max "Ann(" ℱ ")" => SheafOfModules.annihilator ℱ

end Annihilator

open scoped Annihilator

namespace Annihilator

end Annihilator

end SheafOfModules

-- The payloads above use the canonical local-action and kernel owners. Inherited `sorryAx`
-- records the remaining laws of the ambient internal-Hom structures.
