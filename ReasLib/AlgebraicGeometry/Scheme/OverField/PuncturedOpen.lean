/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Punctured opens in schemes over a field

The punctured open at a point of a scheme over a field is the complement of
the point's closure. For a finite family of pointed schemes, the corresponding
open of the product is the intersection of the inverse images of these
complements under the product projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The open complement of the reduced closure of a point of a scheme over a field. -/
def puncturedOpen {k : Type u} [Field k] (C : SchemeOverField k) (Q : C.left) :
    C.left.Opens :=
  (Scheme.PointClosure.closedSubset Q).compl

/-- The product of the punctured opens `C i \ closure {Q i}`, realized as an open of `∏ᶜ C`. -/
def puncturedProductOpen {k : Type u} [Field k] {n : ℕ}
    (C : Fin n → SchemeOverField k) (Q : (i : Fin n) → (C i).left) :
    (∏ᶜ C).left.Opens :=
  ⨅ i, (Pi.π C i).left ⁻¹ᵁ puncturedOpen (C i) (Q i)

end AlgebraicGeometry.SchemeOverField
