/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.EtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.UniverseLift.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.ZariskiComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InternalHom.Bifunctor
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Over
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Complex

/-!
# Étale affine comparison for derived internal Hom

This file constructs the composite `ε^* ∘ tilde` from `D(A)` to `D(𝒪_étale)` on
`Spec(A)` and the canonical comparison from `ε^*` of affine `RHom` to the derived
internal Hom of the pulled-back complexes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory.InternalHom
open CategoryTheory.MonoidalClosed
open Functor.PullbackInternalHom.Left
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.AssociatedModule
open CategoryTheory.MonoidalCategory
open CategoryTheory.Limits
open Opposite

open scoped DifferentialGradedCategory CategoryTheory.CochainComplex.Enriched.Over

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.InternalHom

-- Local declaration justification (metaprogramming implementation): the public
-- cochain map packages private degree maps and their differential law.

end AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
