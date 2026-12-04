/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AffineEquivalence
public import ReasLib.Algebra.Category.ModuleCat.PureExt
public import ReasLib.Algebra.Category.ModuleCat.PureInjective.Resolution.Adeq
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.TensorExtension

/-!
# Ext and associated modules on affine schemes

This module collects ingredients for comparing Ext of associated module sheaves
with pure Ext of modules. It re-exports associated-module functors with values
in the ambient sheaf category, pullback of the sheaf associated to a module under
change of rings, and the affine adequacy framework. The algebraic imports cover
pure injective coresolutions and tensor extension, alongside functoriality of Ext.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe w u

namespace SheafOfModules.AffineAdeq

end SheafOfModules.AffineAdeq

namespace ModuleCat.PureExt

end ModuleCat.PureExt
