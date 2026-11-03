/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FormalFiber.GRing
public import ReasLib.RingTheory.FormalFiber.Maximal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Detecting G-rings at maximal ideals

@stack 07PT

The generic maximal-local criterion for `P`-rings specializes to geometric regularity.  This
file exposes both the formal-fiber formulation used in the source and the equivalent formulation
in terms of G-rings at maximal localizations.
-/

universe u

namespace IsGRing

open FieldAlgebraProperty

variable {R : Type u} [CommRing R]

end IsGRing
