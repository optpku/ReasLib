/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.BaseChange
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover

/-!
# Base change for localized extensions on closed covers

This module collects the base-change imports for the localized extension of bivariant
classes and re-exports the closed-cover setting for localized Chern classes. The
latter gathers Chow groups of closed covers, restriction of bivariant classes, and
derived pullback of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
