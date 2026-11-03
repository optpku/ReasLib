/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally ringed structure from topological stalks

For the opens site of a topological space, local rings at every topological stalk imply the
site-theoretic local-unit dichotomy. This bridge belongs to ringed spaces rather than to any
particular application such as invertible modules or Picard groups.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace StalkLocalRing

end StalkLocalRing

end AlgebraicGeometry.RingedSpace
