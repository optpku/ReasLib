/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local Hom presheaves of a fibred category

For a fibred projection `p : S ⥤ C`, an object `x` over `U`, an object `y` over `V`, and a
base arrow `f : U ⟶ V`, this module packages the presheaf of local morphisms
`x|_T ⟶ (f⁎ y)|_T` on `Over U`.  The underlying canonical construction is
`Pseudofunctor.presheafHom`; this file is the projection-level interface that keeps the target
reindexing attached to the base arrow.

The chosen-cleavage specialization is deliberate: `Functor.fiberPseudofunctor` is the existing
application-level owner for a merely fibred projection.  Consumers which already carry a
specific cleavage can use `Pseudofunctor.presheafHom` directly.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Functor

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

namespace LocalHom.Presheaf

namespace Identity

end Identity

namespace ULift

namespace Restriction

end Restriction

end ULift

end LocalHom.Presheaf

end Functor

end CategoryTheory
