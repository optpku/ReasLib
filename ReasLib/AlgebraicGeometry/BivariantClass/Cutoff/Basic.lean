/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction
public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward

/-!
# Homogeneous cutoff bivariant classes

The carrier is ambient below the cutoff and relative from the cutoff onward.
The three mixed operations are the actual bivariant composition and restriction
maps. No associative multiplication on an arbitrary fixed cutoff is asserted.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

namespace Cutoff

end Cutoff

end AlgebraicGeometry.BivariantClass
