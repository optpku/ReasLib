/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Property

/-!
# Ext comparisons for adequate module sheaves

This module assembles the infrastructure for comparing Ext in the full
subcategory of adequate modules with Ext in the ambient category of module
sheaves. It re-exports maps on Ext, the theory of abelian subcategories and
additive functors, and the categorical properties of adequacy.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open AlgebraicGeometry

noncomputable section

universe w u

namespace SheafOfModules.Adeq

end SheafOfModules.Adeq
