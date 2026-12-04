/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Separated morphisms and open covers

This module re-exports Mathlib's theory of separated morphisms and separated schemes.
A morphism is separated when its diagonal into the fiber product is a closed immersion.
The exported results include testing separatedness on an open cover of the target and
studying the diagonal on affine pieces of the source.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.IsSeparated

end AlgebraicGeometry.IsSeparated
