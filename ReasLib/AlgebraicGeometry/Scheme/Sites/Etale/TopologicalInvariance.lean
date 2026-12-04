/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism

/-!
# Étale sites and universal homeomorphisms

This module re-exports affine étale sites, equivalences of sites, and base change on small
étale sites. It also re-exports the scheme morphism property of being a universal
homeomorphism, meaning that every base change induces a homeomorphism of underlying spaces.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.AffineEtale

end AlgebraicGeometry.Scheme.AffineEtale

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
