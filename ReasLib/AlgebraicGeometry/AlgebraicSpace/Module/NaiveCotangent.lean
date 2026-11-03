/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingHom

/-!
# Naive cotangent complexes of morphisms of algebraic spaces

The naive cotangent complex `NL_f` of a morphism of algebraic spaces is the two-term complex of
`𝒪_X`-modules on `X_étale` obtained by sheafifying the objectwise naive cotangent complex of the
inverse-image structure map `f⁻¹𝒪_Y ⟶ 𝒪_X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open Algebra Algebra.Extension Algebra.Generators
open MvPolynomial
open scoped ZeroObject TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Hom

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
