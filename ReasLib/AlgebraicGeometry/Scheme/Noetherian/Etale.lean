/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Noetherian schemes and the étale site

This module re-exports the theory of Noetherian and locally Noetherian schemes
alongside the big and small étale sites. It also re-exports the categorical
notion of a local object property, whose truth can be checked on the members
of a cover.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsLocallyNoetherian

end AlgebraicGeometry.IsLocallyNoetherian
