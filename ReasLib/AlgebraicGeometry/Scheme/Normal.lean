/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.RingTheory.Normal.Ring

/-!
# Normal schemes

This file defines normality of schemes through the normality of all local rings. It is the
scheme-level counterpart of `IsNormalRing` and exposes both pointwise and global forms for
downstream algebraic-geometry arguments.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- A scheme is normal at `x` when its stalk at `x` is a normal ring. -/
abbrev isNormalAt (x : X) : Prop :=
  _root_.IsNormalRing (X.presheaf.stalk x)

/-- A scheme is normal when it is normal at every point. -/
@[stacks 033I]
abbrev isNormal : Prop :=
  ∀ x : X, X.isNormalAt x

end AlgebraicGeometry.Scheme
