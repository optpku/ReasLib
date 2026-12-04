/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

/-!
# Foundations for refinements of pro-étale coverings

This module re-exports bounded presentations of the big pro-étale site,
whose selected coverings represent ambient pro-étale coverings up to
combinatorial equivalence. It also exposes the Mathlib machinery for scheme
coverings defined by a property of their morphisms.
-/

@[expose] public section

universe u w

open CategoryTheory

namespace AlgebraicGeometry.BigProetaleSite

end AlgebraicGeometry.BigProetaleSite
