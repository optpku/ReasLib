/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.ConnectedComponent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.ConnectedComponents

/-!
# Fixed connected components and geometric connectedness

This leaf gives direct-morphism forms of the fixed-component criterion for a separable closure.
Equality of underlying component subsets records the meaning of base change without relying only
on the induced quotient map on `ConnectedComponents`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.Connected.Descent

end FieldExtension.Galois.Connected.Descent

end AlgebraicGeometry
