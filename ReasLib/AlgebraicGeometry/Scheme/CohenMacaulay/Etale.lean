/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Cohen–Macaulay schemes and étale locality

This module re-exports the affine-local Cohen–Macaulay condition on schemes
and its implication of local Noetherianity. It also re-exports Mathlib's étale
site and the framework for formulating locality of object properties on a site.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.CohenMacaulay

end AlgebraicGeometry.Scheme.CohenMacaulay
