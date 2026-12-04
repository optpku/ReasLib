/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChernClass.Total
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Adams

/-!
# Total Chern class and Adams operation imports

This module re-exports the total Chern class interface and the second Adams
operation on the Grothendieck ring of vector bundles. On a vector bundle
`E`, the operation is given by the difference between the classes of its
second symmetric and second exterior powers.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass.TotalChernClass

end AlgebraicGeometry.ChernClass.TotalChernClass
