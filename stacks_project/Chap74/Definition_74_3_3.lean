/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.DescentData.Canonical
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

/- Definition 74.3.3 (1): The trivial descent datum of a quasi-coherent
`𝒪_X`-module is its canonical datum for the singleton identity family. -/

/- Definition 74.3.3 (2): The canonical descent datum `(F|_{Xᵢ}, can)` is the
pullback of the trivial descent datum along a family of morphisms of algebraic spaces. -/

/- Definition 74.3.3 (3): A quasi-coherent descent datum is effective when it is
isomorphic to the canonical datum of a quasi-coherent module on the target algebraic space. -/

