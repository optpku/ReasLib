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
public import ReasLib.Algebra.Category.ModuleCat.SymmetricAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication on symmetric algebras in `ModuleCat`

Symmetric-algebra multiplication is bundled as a morphism from the tensor square of the
underlying module.  Presheaf and sheaf constructions can transport this concrete datum.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace ModuleCat.symmetricAlgebra

variable {R : Type u} [CommRing R]

/-- Multiplication in a symmetric algebra, bundled as a morphism of modules. -/
@[stacks 01CF "multiplication in a symmetric algebra"]
noncomputable def mul (M : ModuleCat.{u} R) :
    tensorObj M.symmetricAlgebra M.symmetricAlgebra ⟶ M.symmetricAlgebra :=
  ModuleCat.ofHom (LinearMap.mul' R (_root_.SymmetricAlgebra R M))

/-- The multiplicative unit of a symmetric algebra, bundled as a morphism of modules. -/
@[stacks 01CF "unit of a symmetric algebra"]
noncomputable def one (M : ModuleCat.{u} R) :
    𝟙_ (ModuleCat.{u} R) ⟶ M.symmetricAlgebra :=
  ModuleCat.ofHom (Algebra.linearMap R (_root_.SymmetricAlgebra R M))

end ModuleCat.symmetricAlgebra
