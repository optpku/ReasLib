/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.Module.Internal

/-!
# Change of scalars for internal modules

This module constructs restriction of scalars for module objects over internal rings in a
braided cartesian monoidal category.  Its underlying carrier and morphisms are unchanged, while
the scalar action is pulled back along the given internal-ring morphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.AddMonObj CategoryTheory.MonObj

noncomputable section

universe uC vC

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [BraidedCategory C]

namespace ModuleObjCat

namespace RestrictScalars

variable {R S T : RingObjCat C}

/-- The action of `R` on an internal `S`-module obtained by precomposing with
`φ : R ⟶ S`. -/
def smul (φ : R ⟶ S) (M : ModuleObjCat S) : R.X ⊗ M.X ⟶ M.X :=
  (φ.hom ▷ M.X) ≫ M.moduleObj.toModObj.smul

end RestrictScalars

variable {R S T : RingObjCat C}

namespace RestrictScalars

namespace Congr

variable {φ ψ : R ⟶ S}

end Congr

end RestrictScalars

namespace RestrictScalars

namespace Identity

end Identity

end RestrictScalars

namespace RestrictScalars

namespace Comp

variable (φ : R ⟶ S) (ψ : S ⟶ T)

end Comp

end RestrictScalars

namespace RestrictScalars

namespace Equivalence

end Equivalence

end RestrictScalars

end ModuleObjCat

end CategoryTheory
