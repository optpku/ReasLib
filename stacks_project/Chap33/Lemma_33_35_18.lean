/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Regularity.KernelBound

@[expose] public section

open CategoryTheory

universe u

/-
Lemma 33.35.18: for fixed `n`, positive `r`, and `P ∈ ℚ[t]`, there is an integer `m`
such that over every field, the coherent kernel of any short exact presentation of a coherent
sheaf with Hilbert polynomial `P` by the standard rank-`r` finite-free sheaf on projective
`n`-space is `m`-regular.
-/

