/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.RingTheory.RingHom.FaithfullyFlat.Noetherian

/-!
# Locally Noetherian schemes and the smooth site

This module brings together locally Noetherian schemes and the framework
for properties local on a site. It re-exports the big smooth site, whose
covers are jointly surjective smooth families, and the ring-level theory
of Noetherian descent along faithfully flat maps.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsLocallyNoetherian

end AlgebraicGeometry.IsLocallyNoetherian
