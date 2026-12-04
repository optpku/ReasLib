/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Normal schemes and the étale site

This module re-exports normality for schemes, defined by requiring every stalk
of the structure sheaf to be a normal ring. It also re-exports the big and small
étale sites and the framework for testing object properties on covers.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.isNormal

end AlgebraicGeometry.Scheme.isNormal
