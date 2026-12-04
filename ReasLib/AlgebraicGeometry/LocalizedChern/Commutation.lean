/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation
public import ReasLib.AlgebraicGeometry.Scheme.Over.ClosedImmersion

/-!
# Bivariant commutation for localized Chern classes

This module re-exports the setting for composing localized Chern classes as
bivariant classes, including the nonnegative-degree rational setting. It also
provides the closed immersion instance for the underlying map of the induced
morphism of schemes over a base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
