/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Reduced schemes and the étale topology

This module re-exports Mathlib's basic scheme properties, including reducedness,
and the big and small étale sites. It also exports the general framework for
object properties that can be checked on the members of a cover.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsReduced

end AlgebraicGeometry.IsReduced
