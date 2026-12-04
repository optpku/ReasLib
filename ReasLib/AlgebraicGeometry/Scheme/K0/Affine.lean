/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.K0
public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Property.Functor
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Nested

/-!
# Grothendieck groups on affine schemes

This module gathers the Grothendieck groups for perfect complexes and coherent
sheaves together with the affine theory of perfect complexes, pullback of
quasi-coherent complexes, and finite locally free sheaves. These imports
provide the setting for comparing K-theory on an affine scheme with K-theory
over its coordinate ring.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace K0

end K0

namespace K0'

end K0'

end AlgebraicGeometry.Scheme
