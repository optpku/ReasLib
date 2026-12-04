/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.Kummer
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing

/-!
# Kummer sheaves on scheme sites

This module re-exports the Kummer infrastructure for sheaves of rings together
with the commutative structure sheaves used in the associated-module
construction on scheme sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.AssociatedModule

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

end
