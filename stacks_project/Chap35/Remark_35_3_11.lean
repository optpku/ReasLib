/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Amitsur.Descent
public import ReasLib.Algebra.Amitsur.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Cosimplicial.ChangeOfRings
public import ReasLib.Algebra.Module.DescentDatum.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

/- Remark 35.3.11 (1): cartesian modules over a cosimplicial algebra are the module
presheaves whose scalar-extension comparison is invertible for every simplex map. -/
@[stacks 039Y] #check
  (@CosimplicialAlgebra.CartesianModule :
    ∀ {R : Type u} [CommRing R],
      CosimplicialObject (CommAlgCat.{u} R) → Type (u + 1))

/- Remark 35.3.11 (2), source clause (1): faithfully flat base change reduces
effectiveness of module descent data to effectiveness after scalar extension. -/

/- Remark 35.3.11 (3), source clause (2): module descent data are equivalent to
cartesian modules over the Amitsur cosimplicial algebra. -/

/- Remark 35.3.11 (4), source clause (3): a section of `R → A` contracts the
Amitsur cosimplicial algebra onto the constant cosimplicial algebra at `R`. -/

/- Remark 35.3.11 (5), source clause (4): scalar extension along a cosimplicial
homotopy equivalence induces an equivalence between cartesian-module categories. -/

