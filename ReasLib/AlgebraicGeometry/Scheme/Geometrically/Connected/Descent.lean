/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Closeds.Descent

/-!
# Descent of connectedness along a Galois field extension

This leaf owns connectedness descent for schemes over a field.  The maps to
`Spec k` are explicit, so the API is independent of a chosen `Over` instance.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace GeometricallyConnected.Galois.ConnectedSource

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]

end

end GeometricallyConnected.Galois.ConnectedSource

namespace GeometricallyConnected.Descent

section

variable {k : Type u} [Field k]

end

end GeometricallyConnected.Descent

end AlgebraicGeometry
