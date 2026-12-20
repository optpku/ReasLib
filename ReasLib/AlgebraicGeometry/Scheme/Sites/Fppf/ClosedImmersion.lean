/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Pushforward along closed immersions on the big fppf site

This module formulates the existence of a closed immersion whose direct image on
abelian sheaves on the big fppf sites fails to be exact. The direct image is
induced by the functor that pulls back schemes over the target to schemes over
the source.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Fppf
namespace Big

/-- There exists a closed immersion of schemes whose big fppf pushforward on
abelian sheaves is not exact. -/
def existsNonexactPushforwardForClosedImmersion : Prop :=
  ∃ (X Y : Scheme.{u}) (f : X ⟶ Y), IsClosedImmersion f ∧
    ¬ exactFunctor
      (Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1})
      (Sheaf (Scheme.fppfTopology.over Y) AddCommGrpCat.{u + 1})
      ((Over.pullback f).sheafPushforwardContinuous (AddCommGrpCat.{u + 1})
        (Scheme.fppfTopology.over Y) (Scheme.fppfTopology.over X))

end Big
end Fppf
end Scheme
end AlgebraicGeometry
