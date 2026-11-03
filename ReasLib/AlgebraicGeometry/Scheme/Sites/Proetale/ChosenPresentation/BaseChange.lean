/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Big
public import ReasLib.CategoryTheory.Limits.Over.CartesianSquare
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Pullback
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Base change on chosen pro-étale sites

A cartesian square in a chosen big pro-étale presentation induces the mixed
small-to-big comparison between direct and inverse images, using the chosen
small-site pullback.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite
namespace BaseChange

end BaseChange
end AlgebraicGeometry.ChosenBigProetaleSite
