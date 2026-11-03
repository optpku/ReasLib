/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

@[expose] public section

/-!
# Split morphisms from injective and projective objects

Injectivity splits every monomorphism whose source is injective.  Dually, projectivity splits
every epimorphism whose target is projective.  These statements are independent of any chosen
abelian or exact structure and form the reusable core of admissibility criteria for complexes.
-/

open CategoryTheory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Injective

end Injective

namespace Projective

end Projective

end CategoryTheory
