/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ChernClass.Modification
import StacksCheckRecall

@[expose] public section

open CategoryTheory ComplexShape

universe u v

/- Lemma 42.46.5: a perfect derived module whose Chern classes are defined acquires,
after any integral locally finite type base change and one modification, a bounded
constant-rank finite locally free representative computing every restricted Chern class. -/

