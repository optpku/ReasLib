/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.AdicQuotient
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType

/-!
# Adic systems of topologically finite type algebras

An adically complete algebra with finite-type special fiber determines a
finite-type adic inverse system by taking its positive adic quotients.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CommAlgCat.TopologicallyFiniteType

variable {A : Type u} [CommRing A]

end CommAlgCat.TopologicallyFiniteType
