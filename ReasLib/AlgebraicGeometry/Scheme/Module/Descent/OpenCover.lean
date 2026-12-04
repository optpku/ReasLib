/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Quasi-coherent descent tools for open covers

This module re-exports descent data for quasi-coherent sheaves, including the
presentation with chosen pairwise and triple overlaps. It also exposes the
restriction of a functor to full subcategories when it preserves their defining
object properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.QCoh.OpenCover

variable {S : Scheme.{u}}

namespace restriction

end restriction

namespace DescentData

end DescentData

end AlgebraicGeometry.Scheme.QCoh.OpenCover
