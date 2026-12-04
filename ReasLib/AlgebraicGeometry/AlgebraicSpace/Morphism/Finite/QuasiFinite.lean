/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite

/-!
# Finite and quasi-finite morphisms of algebraic spaces

This module re-exports the definitions of integral and finite morphisms, which
are tested by base change along maps from affine schemes. It also re-exports
the definition of quasi-finite morphisms as morphisms of finite type that
are locally quasi-finite.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QuasiFinite

end QuasiFinite

end AlgebraicGeometry.AlgebraicSpace
