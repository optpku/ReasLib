/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Unibranch

/-!
# Unibranch schemes at a point

This leaf gives the stalkwise scheme formulation of unibranch and
geometrically unibranch local rings.  The ring-level reduction-normalization
owner remains in `ReasLib.RingTheory.LocalRing.Unibranch`.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- A scheme `X` is unibranch at `x` when its local ring at `x` is unibranch. -/
@[stacks 0BQ2 "unibranch at a scheme point"]
abbrev isUnibranchAt (x : X) : Prop :=
  _root_.IsUnibranch (X.presheaf.stalk x)

/-- A scheme is unibranch when it is unibranch at every point. -/
@[stacks 0BQ2 "unibranch scheme"]
abbrev isUnibranch : Prop :=
  ∀ x : X, X.isUnibranchAt x

end AlgebraicGeometry.Scheme
