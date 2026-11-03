/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Point.IntegralDecomposition
import StacksCheckRecall

@[expose] public section

universe u v

open scoped TensorProduct

/- Lemma 37.42.1: an integral algebra with finite prime fiber and finite
maximal separable residue subextensions admits, after a pointed étale base
change, a finite product decomposition into integral singleton-fiber factors
whose selected residue extensions are purely inseparable. -/

