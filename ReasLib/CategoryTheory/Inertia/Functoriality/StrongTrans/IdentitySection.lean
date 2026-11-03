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
# The identity-section strong transformation for ordinary inertia

In a stable universe, the identity-automorphism section is a strong transformation
from the identity pseudofunctor to ordinary inertia.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

namespace CategoryTheory.Inertia

namespace pseudofunctor.identitySection

variable {C D : Cat.{v, max w v}}

namespace Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Implementation

namespace strongTrans

end strongTrans

end pseudofunctor.identitySection

end CategoryTheory.Inertia
