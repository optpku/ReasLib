/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Étale-local characterizations of effective Cartier divisors

Principal closed subschemes and pointed affine étale presentations characterize
when a closed subspace of an algebraic space is an effective Cartier divisor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The principal closed subscheme cut out by a global section `f` of `U`, viewed
over `S`. When `U` is affine with coordinate ring `A`, this is `Spec(A / (f))`. -/
def principalSubschemeOver {S : Scheme.{u}} (U : Over S) (f : Γ(U.left, ⊤)) :
    Over S :=
  Over.mk ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι ≫ U.hom)

/-- The structure morphism of `principalSubschemeOver U f` is the composite of the
principal closed immersion with `U.hom`. -/
theorem principalSubschemeOver_hom {S : Scheme.{u}} (U : Over S)
    (f : Γ(U.left, ⊤)) :
    (principalSubschemeOver U f).hom =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι ≫ U.hom :=
  rfl

/-- The inclusion of the principal closed subscheme cut out by `f` into `U`,
viewed as a morphism of algebraic spaces over `S`. For affine `U = Spec(A)`,
its domain is `Spec(A / (f))`. -/
def principalι {S : Scheme.{u}} (U : Over S) (f : Γ(U.left, ⊤)) :
    ofOver (principalSubschemeOver U f) ⟶ ofOver U :=
  ofOverMap
    (Over.homMk (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι rfl)

/-- `principalι U f` is `ofOverMap` of the `Over S` morphism induced by the
principal closed immersion. -/
theorem principalι_spec {S : Scheme.{u}} (U : Over S) (f : Γ(U.left, ⊤)) :
    principalι U f =
      ofOverMap
        (Over.homMk
          (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι rfl) :=
  rfl

namespace ClosedSubspace

end ClosedSubspace

namespace IsEffectiveCartierDivisor

namespace existsSurjectiveEtaleScheme

end existsSurjectiveEtaleScheme

namespace forallEtaleScheme

end forallEtaleScheme

end IsEffectiveCartierDivisor

end AlgebraicGeometry.AlgebraicSpace
