/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.LocalizedChern.Definedness
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Over.ClosedImmersion

/-!
# Mixed bivariant imports for localized Chern classes

This module re-exports the localized Chern class and definedness interfaces
together with the bivariant cutoff setup, which uses ambient classes below
the cutoff and relative classes from the cutoff onward. It also exports
the closed immersion instance for the underlying maps of over-schemes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

namespace Situation

end Situation

end AlgebraicGeometry.LocalizedChern
