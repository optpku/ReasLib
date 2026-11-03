/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Domain
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced

/-!
# Canonical partial map on the domain of definition

If `X` is reduced and `Y` is separated, a rational map `φ : X ⤏ Y` is
represented by a unique morphism on its domain of definition, obtained by
gluing representative homs along the cover of that domain.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.ConcreteCategory
  CategoryTheory.Functor.relativelyRepresentable Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace RationalMap

end RationalMap

namespace PartialMap

end PartialMap

end AlgebraicGeometry.AlgebraicSpace
