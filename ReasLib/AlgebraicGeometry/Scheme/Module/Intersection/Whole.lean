/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Degree

/-!
# Whole-scheme intersection degree

This leaf records the canonical bottom-ideal closed subscheme and the
specialization of intersection degree to it.  Both the ambient scheme and the
closed subscheme use the canonical scheme-module tensor product.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Intersection

end AlgebraicGeometry.Scheme.Modules.Intersection
