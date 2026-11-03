/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.CardinalGeneration
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 39.15.7: if the source and target of a groupoid scheme are flat, one cardinal
uniformly bounds a directed, exhaustive family of generated equivariant quasi-coherent
submodules of every equivariant quasi-coherent module. -/

