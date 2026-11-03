/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.HenselianPresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.WeilDivisor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.ClosedPushforward

/-! # Cycle contributions of meromorphic sections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory Opposite PresheafOfModules
open Function Set Topology
open AlgebraicGeometry.AlgebraicSpace.FieldValuedPoint
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

variable (δ : Points B → ℤ) 

variable (n : ℤ) 

end Hom

end AlgebraicGeometry.AlgebraicSpace
