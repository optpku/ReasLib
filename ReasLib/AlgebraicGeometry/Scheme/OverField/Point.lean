/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# The terminal scheme over a field

The identity on the spectrum of a field is terminal in the slice category
of schemes over that spectrum. `SchemeOverField.point` uses the chosen
terminal object to represent this scheme and supplies its terminality
and the canonical isomorphism to the chosen terminal object.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The spectrum of `k`, represented by the terminal scheme over `k`. -/
def point (k : Type u) [Field k] : SchemeOverField k :=
  ⊤_ (SchemeOverField k)

/-- The chosen spectrum of a field is terminal among schemes over that field. -/
def pointIsTerminal (k : Type u) [Field k] : IsTerminal (point k) :=
  terminalIsTerminal

/-- The canonical comparison between the field point and the chosen terminal object. -/
def pointIsoTerminal (k : Type u) [Field k] :
    point k ≅ ⊤_ (SchemeOverField k) :=
  Iso.refl _

end AlgebraicGeometry.SchemeOverField
