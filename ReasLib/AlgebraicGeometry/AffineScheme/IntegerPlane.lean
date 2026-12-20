/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The affine plane over the integers

`AlgebraicGeometry.AffinePlaneInt.affinePlaneInt` is the spectrum of the
polynomial ring in two variables over `ℤ`. The section `coordX` is the global
regular function obtained from the first polynomial variable via the canonical
identification of the global sections of the spectrum with its coordinate ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.AffinePlaneInt

/-- The affine plane `Spec (CommRingCat.of (MvPolynomial (Fin 2) ℤ))`. -/
abbrev affinePlaneInt : Scheme :=
  Spec (CommRingCat.of (MvPolynomial (Fin 2) ℤ))

/-- The global section of `affinePlaneInt` corresponding to the coordinate
`x = MvPolynomial.X 0`. -/
abbrev coordX : Γ(affinePlaneInt, ⊤) :=
  (Scheme.ΓSpecIso _).inv (MvPolynomial.X (0 : Fin 2))

end AlgebraicGeometry.AffinePlaneInt
