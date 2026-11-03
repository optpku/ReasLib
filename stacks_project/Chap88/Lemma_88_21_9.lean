/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.RigSurjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicSpace FormalAlgebraicSpace AffineFormalAlgebraicSpace

universe u

/- Lemma 88.21.9: Finite type and flatness of all positive truncations of a
complete algebra over a Noetherian complete adic ring, together with faithful
flatness of the special fiber, imply rig-surjectivity of the formal-spectrum map. -/

