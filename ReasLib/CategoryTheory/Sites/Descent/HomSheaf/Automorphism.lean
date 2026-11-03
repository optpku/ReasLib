/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Conj
public import ReasLib.CategoryTheory.Fibered.InGroupoids.AbelianAutomorphisms
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Automorphism sheaves of fibered groupoids

For a category fibred in groupoids with abelian automorphism groups, this
module constructs its automorphism presheaves and sheaves first in
`CommGrpCat`.  The additive form used by cohomology is then obtained through
mathlib's canonical `CommGrpCat.toAddCommGrp` equivalence, rather than by
declaring a second addition law from categorical composition.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Functor.IsFibered.InGroupoids

variable {C : Type uC} {S : Type uS}
variable [Category.{vC} C] [Category.{vS} S]
variable (p : S ⥤ C) [Functor.IsFibered.InGroupoids p]
variable [Automorphism.IsAbelian p]

namespace Automorphism

end Automorphism

namespace Automorphism

end Automorphism

end Functor.IsFibered.InGroupoids

end CategoryTheory
