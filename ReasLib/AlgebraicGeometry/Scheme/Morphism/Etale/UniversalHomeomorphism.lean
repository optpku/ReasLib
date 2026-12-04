/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism

/-!
# Étale morphisms and universal homeomorphisms

This module re-exports étale morphisms, pullback in over categories, and
universal homeomorphisms of schemes. A universal homeomorphism induces a
homeomorphism of underlying spaces after every base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Etale

end AlgebraicGeometry.Etale
