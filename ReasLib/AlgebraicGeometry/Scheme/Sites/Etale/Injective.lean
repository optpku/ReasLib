/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction

/-!
# Small and big étale sites and K-injective complexes

This module re-exports the comparison of the small and big étale topoi,
including compatibility with base change, and the infrastructure for
exact inverse image on derived categories of abelian sheaves. It also
re-exports the setup for K-injectivity under exact adjunctions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

end AlgebraicGeometry.Scheme.Etale.SmallToBig

end
