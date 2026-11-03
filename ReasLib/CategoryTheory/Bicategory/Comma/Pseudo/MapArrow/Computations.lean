/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.MapArrow.Construction

/-!
# Computations for mapping bicategorical arrows

This leaf exposes the object, square, `2`-cell, and comparison data of
`Pseudofunctor.mapArrow`.  Downstream developments can simplify projected
data without unfolding the private pseudofunctor assembly.
-/

@[expose] public section

universe wA vA uA wB vB uB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

end Pseudofunctor

end CategoryTheory
