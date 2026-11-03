/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Sites.FiniteRefinement
public import ReasLib.CategoryTheory.Sites.Point.SeparatingSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Enough points and indexed point families

This module supplies the indexed-family interface to the canonical
`GrothendieckTopology.HasEnoughPoints` and
`ObjectProperty.IsConservativeFamilyOfPoints` owners.  It also records the
stalkwise tests and the cover-local criterion that are useful when constructing
enough points on a site.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w w' w''

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace PointFamily

section Stalkwise

variable [LocallySmall.{w} C]
variable {ι : Type w'} (p : ι → Point.{w} J)
variable {F G : Sheaf J (Type w)}

variable {K : Type w''} [Category K] [FinCategory K]
variable {D : K ⥤ Sheaf J (Type w)}

end Stalkwise

section Exactness

variable [LocallySmall C]

end Exactness

end PointFamily

namespace HasEnoughPoints

section Stalkwise

variable [LocallySmall C]

end Stalkwise

end HasEnoughPoints

end CategoryTheory.GrothendieckTopology
