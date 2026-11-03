/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.FaithfullyFlat
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂ u

/- Remark 35.4.4 (1): an exact functor between abelian categories which reflects zero
objects reflects monomorphisms. -/

/- Remark 35.4.4 (2): an exact functor between abelian categories which reflects zero
objects reflects epimorphisms. -/

/- Remark 35.4.4 (3): extension of scalars along a faithfully flat homomorphism of
commutative rings is exact. -/

/- Remark 35.4.4 (4): extension of scalars along a faithfully flat homomorphism reflects
zero objects. -/

/- Remark 35.4.4 (5): extension of scalars along a faithfully flat homomorphism reflects
monomorphisms. -/

/- Remark 35.4.4 (6): extension of scalars along a faithfully flat homomorphism reflects
epimorphisms. -/

