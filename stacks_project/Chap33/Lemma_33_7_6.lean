/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.IsSepClosed

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 33.7.6: Let `K / k` be an extension of fields and let `X` be a scheme over `k`.
If `k` is separably algebraically closed, then the canonical morphism `X_K ⟶ X` induces a
bijection on connected components. -/

/- The in-particular clause: over a separably closed field, a scheme is geometrically connected
if and only if it is connected. -/

