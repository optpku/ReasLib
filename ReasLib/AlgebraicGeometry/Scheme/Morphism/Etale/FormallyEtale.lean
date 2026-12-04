/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale

/-!
# Étale and formally étale morphisms

This module re-exports étale morphisms and the scheme-level theory of formal
étaleness. Formal étaleness is expressed on the coordinate rings of compatible
affine opens and is stable under composition and base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Etale

end AlgebraicGeometry.Etale
