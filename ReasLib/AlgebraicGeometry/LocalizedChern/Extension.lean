/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.BaseChange
public import ReasLib.AlgebraicGeometry.BivariantClass.Envelope

/-!
# Localized Chern classes and envelopes

This module re-exports the base-change setting for localized Chern classes
together with the bivariant envelope interface. The exports include restriction
of bivariant classes, Chow groups in the presence of envelopes, and base change
of envelopes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
