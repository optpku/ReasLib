/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.ModuleTensor
import StacksCheckRecall

/-! @stack 07MB -/

@[expose] public section

/-
20.25.3.2 (07MB):

`Tot (Tot (Cech 𝒰 F) ⊗[ℤ] Tot (Cech 𝒰 G)) ⟶
  Tot (Cech 𝒰 (Tot (F ⊗[ℤ] G)))`.

The main owner uses the genuine universe-polymorphic tensor bifunctor on `ModuleCat ℤ`.  Its
generic layer keeps the coefficient bifunctor explicit, assembles the four homogeneous degrees
with the Koszul cross sign, and therefore does not identify tensor product with the Cartesian
monoidal structure on additive groups.
-/

end
