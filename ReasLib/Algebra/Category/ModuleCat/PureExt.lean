/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.TensorExtension

/-!
# Imports for pure Ext

This module re-exports the derived-category definition of Ext and the computation of
Ext via injective resolutions. It also brings in tensor extension for module-valued
functors on algebras, together with adequacy and restriction to finitely presented algebras.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe w u

namespace ModuleCat.PureExt

end ModuleCat.PureExt
