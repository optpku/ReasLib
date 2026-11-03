/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Basis

/-!
# Realizing covers in chosen big-site presentations

Covers with represented sources can be represented up to componentwise
isomorphism. Arbitrary pro-étale covers instead admit bounded-site refinements
(see `BigProetaleSite.exists_coveringFamily_refining`).
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.ChosenBigSite

variable {P : Precoverage Scheme.{u}}

end AlgebraicGeometry.ChosenBigSite
