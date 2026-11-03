/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PerfectApproximation.Restriction

@[expose] public section

universe u

/- Lemma 36.14.3: let `T` be a closed subset of a scheme `X`, let `U ⊆ X` be an open
subscheme containing `T`, let `E` have quasicoherent cohomology, and let `m : ℤ`. If
approximation holds for `(T, E|_U, m)` over `U` and every `H^i(E)` with `m ≤ i` is supported
on `T`, then approximation holds for `(T, E, m)` over `X`. -/

