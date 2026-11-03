/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension.Obstruction

open CategoryTheory
open AlgebraicGeometry (RingedSpace)
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Hom.ModuleExtension
open scoped AlgebraicGeometry

universe u

/- Lemma 91.4.2: For a first-order thickening of ringed spaces, endpoint maps between two
mixed-scalar module extensions with commuting infinitesimal-map square have an obstruction in
Ext¹ of the source cokernel by the target kernel. It vanishes exactly when a compatible middle
map exists. -/

