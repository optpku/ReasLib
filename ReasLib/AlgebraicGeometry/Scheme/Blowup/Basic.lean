/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
import Mathlib.Tactic.CrossRefAttribute

/-!
# Blowups and admissible blowups

This file packages the universal property of a blowup in an ideal sheaf and defines blowups whose
centers are finitely presented and disjoint from a chosen open subscheme.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory
open Scheme.IdealSheafData

section

variable {X X' : Scheme.{u}} {I : X.IdealSheafData}

end

end AlgebraicGeometry

namespace AlgebraicGeometry

namespace IsBlowup

end IsBlowup

end AlgebraicGeometry
