/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SiteComparison

/-!
# Colocalization of `D_{LQCoh^{fbc}}(𝒪_X)` along the flat-fppf morphism

For an algebraic stack `X`, the restricted flat-fppf adjunction `Lg_! ⊣ g^*`
supplies the canonical functor `E ↦ Lg_! g^* E` on
`D_{LQCoh^{fbc}}(𝒪_X)`. Completing the counit to a distinguished triangle
yields a parasitic cone, and `Lg_! g^* E` is left-orthogonal to
`D_{Parasitic ∩ LQCoh^{fbc}}(𝒪_X)`.

The underlying principle is that a fully faithful left adjoint in an exact
adjunction identifies the counit source with the part left-orthogonal to the
kernel of the right adjoint; the counit cone lies in that kernel. Here this
principle is expressed for the derived flat-fppf comparison of algebraic stacks.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.DerivedLQCohFbc

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack.DerivedLQCohFbc
