/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.FieldExtension

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 33.30.3: let `k' / k` be a field extension. Let `X` be a scheme over `k` such that `X`
is quasi-compact and quasi-separated, and `Γ(X, ⊤)` is semilocal, for example when
`Γ(X, ⊤)` is finite-dimensional over `k`. Then the pullback map `Pic(X) → Pic(X_{k'})` is
injective. -/

