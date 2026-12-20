/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.RingTheory.Gorenstein.Local

/-!
# Gorenstein schemes

A scheme is Gorenstein if it is locally Noetherian and every stalk of its structure sheaf
is a Gorenstein local ring. The `Scheme.Gorenstein` class provides a locally Noetherian
instance for such schemes.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme is Gorenstein if it is locally Noetherian and all of its local rings are
Gorenstein. -/
class Gorenstein (X : Scheme.{u}) : Prop where
  /-- A Gorenstein scheme is locally Noetherian. -/
  isLocallyNoetherian : IsLocallyNoetherian X
  /-- Every local ring of a Gorenstein scheme is Gorenstein. -/
  stalkIsGorenstein (x : X) : IsGorensteinLocalRing (X.presheaf.stalk x)

namespace Gorenstein

/-- A Gorenstein scheme carries its canonical locally Noetherian instance. -/
instance instIsLocallyNoetherian (X : Scheme.{u}) [h : Gorenstein X] :
    IsLocallyNoetherian X := h.isLocallyNoetherian

end Gorenstein

end AlgebraicGeometry.Scheme
