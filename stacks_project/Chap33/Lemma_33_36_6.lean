/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Properties

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/-!
# Lemma 33.36.6 compatibility entry point

The reusable relative-Frobenius universal-homeomorphism, integrality, and
residue-field property instances are owned by
`ReasLib.AlgebraicGeometry.Scheme.Frobenius.Properties`.
-/

/- Lemma 33.36.6: if `S` has prime characteristic `p`, then the relative Frobenius of
`f : X ⟶ S` is a universal homeomorphism, is integral, and induces purely inseparable
residue field extensions. -/

