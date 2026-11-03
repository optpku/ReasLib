/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import ReasLib.RingTheory.Derivation.RegularQuotient
public import ReasLib.RingTheory.RegularLocalRing.SerreCondition
public import ReasLib.RingTheory.Smooth.Regularity.RegularBase
import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular hypersurfaces controlled by a derivation

@stack 07PG
-/

@[expose] public section

open Polynomial PolynomialModule

universe u

namespace Derivation

variable {R : Type u} [CommRing R] [IsRegularRing R] {f : R}

end Derivation
