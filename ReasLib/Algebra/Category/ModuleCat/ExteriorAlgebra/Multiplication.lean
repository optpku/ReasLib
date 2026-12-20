/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication on exterior algebras in `ModuleCat`

The algebra multiplication is bundled as a morphism from the tensor square of the underlying
module.  Presheaf and sheaf constructions can transport this explicit linear-algebra datum.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace ModuleCat.exteriorAlgebra

variable {R : Type u} [CommRing R]

/-- Multiplication in an exterior algebra, as a morphism from its tensor square. -/
@[stacks 01CF "multiplication in an exterior algebra"]
noncomputable def mul (M : ModuleCat.{u} R) :
    tensorObj M.exteriorAlgebra M.exteriorAlgebra ⟶ M.exteriorAlgebra :=
  ModuleCat.ofHom (LinearMap.mul' R (ExteriorAlgebra R M))

/-- The multiplicative unit of an exterior algebra, bundled as a morphism of modules. -/
@[stacks 01CF "unit of an exterior algebra"]
noncomputable def one (M : ModuleCat.{u} R) :
    𝟙_ (ModuleCat.{u} R) ⟶ M.exteriorAlgebra :=
  ModuleCat.ofHom (Algebra.linearMap R (ExteriorAlgebra R M))

end ModuleCat.exteriorAlgebra
