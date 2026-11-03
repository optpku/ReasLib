/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.ValuationRing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace Scheme.Hom Scheme.Modules

noncomputable section

universe u

/- Lemma 37.33.3: an invertible module on a proper flat finitely presented scheme over a
valuation ring is trivial if its generic-fiber pullback is trivial, its special fiber is
integral, and the canonical map from the generic-point residue field to generic-fiber global
functions is bijective. -/

