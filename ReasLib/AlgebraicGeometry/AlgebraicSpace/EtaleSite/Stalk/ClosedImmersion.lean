/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange

/-!
# Stalk comparison for a closed immersion of algebraic spaces

Evaluation on represented pullbacks of étale neighborhoods defines the canonical map
from a direct-image stalk to the original stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GeometricPoint

variable {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]

set_option backward.privateInPublic true in
private abbrev closedImmersionRepresentable : yoneda.relativelyRepresentable i :=
  (IsClosedImmersion.presheaf (f := i)).1

-- Module visibility justification: retain the pullback and evaluation constructions as private
-- implementation details of the public comparison, as in the existing field-valued-point API.

-- Module visibility justification: state the germ computation using the same private
-- pullback and evaluation constructions without adding public implementation names.

end GeometricPoint

end AlgebraicGeometry.AlgebraicSpace
