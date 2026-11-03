/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison

/-!
# Quasi-Isomorphism Criteria for Double-Complex Comparisons

The canonical axis-to-total maps are defined in `DoubleComplex/TotalComparison`.  This higher
leaf adds support and transverse-exactness hypotheses only where quasi-isomorphism conclusions
need them.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex

noncomputable section

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Total.Map

end Total.Map

namespace ZeroRow

namespace ToTotal

end ToTotal

end ZeroRow

namespace ZeroColumn

namespace ToTotal

end ToTotal

end ZeroColumn

end HomologicalComplex₂
