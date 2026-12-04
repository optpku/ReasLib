/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Functor.PresheafFiber.Map
public import Mathlib.AlgebraicGeometry.Spec

/-!
# Henselizations and maps of étale sites

This module re-exports scheme henselizations, the map on geometric points
given by postcomposition, and base change on small étale sites. It also
provides access to étale stalk rings and the presheaf fiber framework used
to describe them.
-/

open CategoryTheory CategoryTheory.Limits Opposite CategoryOfElements
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace StrictHenselization

end StrictHenselization

end AlgebraicGeometry.Scheme

end
