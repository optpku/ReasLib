/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps.BaseChange

/-!
# Imports for definedness of derived Chern classes

This module publicly imports envelope descent for derived Chern classes
and bounded complexes of finite locally free module sheaves. Such
complexes provide local models for perfect complexes. The module also
imports base change for Chern operations on envelope models.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.ChernClass.Derived

end AlgebraicGeometry.ChernClass.Derived
