/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy

/-!
# Frobenius on standard polynomial resolutions

For a prime vanishing in the base ring, the Frobenius square induces a map of standard
polynomial resolutions. This map is simplicially homotopic to degreewise Frobenius; both
maps take values in the resolution restricted along base Frobenius.
-/

@[expose] public section

open CommRingCat.Under.FreeAlgebra
open CategoryTheory
open Opposite
open Under

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

namespace Frobenius

variable (p : ℕ) [Fact p.Prime]

end Frobenius

end CategoryTheory.CommRingCat.Under.PolynomialResolution
