/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Comparison
import StacksCheckRecall

open CategoryTheory

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w

/- 08M8::statement_repair::1 — 91.9.1.1: a morphism of thickenings of ringed topoi `(f, f')` is given by the
commutative square of morphisms of ringed topoi with vertices
`(Sh(C), O)`, `(Sh(D), O')`, `(Sh(B), O_B)`, `(Sh(B'), O_{B'})`, whose horizontal
arrows are thickenings. This is assembled by `homMk`, with `upper = i`,
`left = f`, `right = f'`, `lower = t`, and `cell : TwoIso (comp i f') (comp f t)`. -/

