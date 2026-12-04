/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Compactification
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation
public import ReasLib.AlgebraicGeometry.Scheme.Over.ClosedImmersion

/-!
# Bivariant commutation in the compactification setting

This module brings together the compactification setting for localized Chern classes
and the bivariant composition interface. It re-exports the closed immersion instance
that lets a closed immersion into the target scheme serve as a morphism over the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
