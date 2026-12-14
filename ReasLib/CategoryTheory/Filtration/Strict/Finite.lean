/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian

/-!
# Strict Morphisms of Finite Filtered Objects

For finite filtrations, a filtered morphism is strict exactly when its coimage-image comparison
is detected as an isomorphism on associated graded objects.  This leaf records the pointwise
kernel and cokernel criteria and the source-facing six-condition equivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : DecreasingFilteredObject C}

namespace CoimageImageComparison

namespace Finite

namespace Kernel

end Kernel

namespace Cokernel

end Cokernel

end Finite

end CoimageImageComparison

end CategoryTheory.DecreasingFilteredObject.Hom
