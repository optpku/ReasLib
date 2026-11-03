/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.ReconstructionOverField

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

/- Lemma 56.7.8. A linear equivalence of coherent modules on finite-type schemes over a field,
with separated source and reduced target, is naturally isomorphic to pullback along an
isomorphism over the field followed by tensoring with an invertible module. -/

