/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.QuasiCompact
import StacksCheckRecall

/-!
# Quasi-compact morphisms induce quasi-compact maps on points

A quasi-compact morphism of algebraic spaces induces a quasi-compact map of
underlying point spaces: inverse images of quasi-compact opens are quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 67.8.3: Let `S` be a scheme. If `f : X ⟶ Y` is a quasi-compact morphism
of algebraic spaces over `S`, then the underlying map `|f| : |X| ⟶ |Y|` of
topological spaces is quasi-compact. -/

