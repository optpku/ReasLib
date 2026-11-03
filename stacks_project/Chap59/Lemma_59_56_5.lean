/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisInvariants
import StacksCheckRecall

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

@[expose] public section

universe u

open AlgebraicGeometry.Scheme.Etale

/- Lemma 59.56.5: global sections of an étale sheaf on a field spectrum are
in functorial bijection with the Galois invariants of its geometric stalk. -/

