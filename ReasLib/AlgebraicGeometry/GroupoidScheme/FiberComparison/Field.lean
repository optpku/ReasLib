/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.LocalIsomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.RepresentedBy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small

/-!
# Source base change for groupoid schemes over fields

This module compares points of the arrow scheme after extending the field over which the
object scheme is defined.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
