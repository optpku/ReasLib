/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Finite morphisms, underlying maps, and Noetherian schemes

This module re-exports Mathlib's theory of finite morphisms, which can be checked on an affine
open cover of the target by checking affineness of the preimages and finiteness of the induced
ring maps. It also re-exports properties of the underlying topological maps of scheme morphisms
and the theory of Noetherian and locally Noetherian schemes.
-/

open CategoryTheory

universe u

@[expose] public section

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
