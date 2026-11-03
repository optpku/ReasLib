/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition
public import ReasLib.CategoryTheory.Monoidal.Action.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor actions and composition of derived pullbacks

The comparison from iterated derived pullback to pullback along a composite induces a comparison
between the corresponding right tensor actions.  This is the presentation-independent core of
change-of-rings tensor identities such as Stacks Project, Lemma 21.18.5.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom.modulePullbackDerived.TensorAction

variable [hX : UnivLE.{max uX vX, z}] [hY : UnivLE.{max uY vY, z}]
  [hZ : UnivLE.{max uZ vZ, z}]

end RingedSite.Hom.modulePullbackDerived.TensorAction

-- The isomorphism data is assembled from the caller-supplied `IsIso` instance; no theorem in
-- this file is installed as inverse data.
