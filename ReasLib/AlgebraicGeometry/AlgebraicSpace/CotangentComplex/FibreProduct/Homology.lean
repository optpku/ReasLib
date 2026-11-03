/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.FibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.FibreProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of the fibre-product cotangent cone
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint
open AlgebraicGeometry.AlgebraicSpace.Cotangent

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent.FibreProduct

variable {S : Scheme.{u}} {B X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Cotangent.FibreProduct
