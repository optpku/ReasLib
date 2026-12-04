/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map

/-!
# Ingredients for étale base change

This module re-exports scheme pullbacks and the quasi-compactness and
quasi-separatedness conditions on scheme morphisms. It also brings together
pullback on small étale sites and higher direct images of abelian sheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

namespace BaseChange

end BaseChange

end AlgebraicGeometry.Scheme.Etale

end

end
