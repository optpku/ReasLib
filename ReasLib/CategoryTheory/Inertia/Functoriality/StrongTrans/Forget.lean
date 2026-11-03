/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Functoriality.Computations.Naturality
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.Tactic.CrossRefAttribute

/-!
# The forgetful strong transformation for ordinary inertia

In a universe stable under the inertia construction, the forgetful functors form a
strong transformation from the inertia pseudofunctor to the identity pseudofunctor.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

namespace CategoryTheory.Inertia

namespace pseudofunctor.forget

variable {C D : Cat.{v, max w v}}

namespace Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Implementation

/- The component and coherence fields are explicit data/proof owners; only the
coherence side remains deferred at the statement stage. -/

namespace strongTrans

end strongTrans

end pseudofunctor.forget

end CategoryTheory.Inertia
