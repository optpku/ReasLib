/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Spec.BasicOpen.FaithfullyFlat
public import ReasLib.LinearAlgebra.UniversallyInjective.FaithfullyFlat

/-!
# Principal open closures and universal injectivity

This module re-exports the scheme-theoretic closure of finite unions of principal
opens and the theory of faithfully flat ring maps. It also re-exports the result
that the linear map from a base ring to a faithfully flat algebra stays injective
after tensoring with any module over the base ring.
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry.Spec.BasicOpenUnion

variable {R : Type u} [CommRing R] {n : ℕ}

end AlgebraicGeometry.Spec.BasicOpenUnion
