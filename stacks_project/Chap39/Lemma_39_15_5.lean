/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.FiniteType
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 39.15.5: if the object and arrow schemes of a groupoid scheme are affine and
global sections on the arrow scheme are free over global sections on the object scheme via
the source map, then every equivariant quasi-coherent module is a small filtered colimit of
equivariant quasi-coherent modules whose underlying module sheaves are of finite type. -/

