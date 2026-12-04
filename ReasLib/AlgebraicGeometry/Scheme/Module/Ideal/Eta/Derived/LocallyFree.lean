/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Derived.Perfect
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite locally free representatives and derived décalage

This module re-exports the property that a derived module on a ringed space admits a single
cochain complex representative that is locally bounded above and below, with finite locally free
terms. It also re-exports the scheme modules for derived décalage along an ideal sheaf and the
associated perfectness framework.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTriple

end AlgebraicGeometry.Scheme.IsGoodTriple
