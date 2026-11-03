/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.CategoryTheory.CommSq

/-!
# Diagonal homotopies of standard polynomial resolutions

A diagonal factorization of a commutative square identifies the induced map of standard
polynomial resolutions, up to simplicial homotopy, with the composite through the diagonal
and the identity-algebra standard resolution.
-/

@[expose] public section

open CategoryTheory
open Opposite
open Under
open CommRingCat.Under
open PolynomialResolution

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under
namespace PolynomialResolution

end PolynomialResolution
end CategoryTheory.CommRingCat.Under

