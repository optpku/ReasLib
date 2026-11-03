/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Ext.Finite

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure

universe u

/- Lemma 36.11.7: if `X` is proper over a Noetherian ring `A`, then every
`A`-module `Ext⁽n⁾(K, L)` is finite when `K` has bounded-above coherent cohomology
and `L` has bounded-below coherent cohomology. -/

