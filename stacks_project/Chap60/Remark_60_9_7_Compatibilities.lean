/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism.Compatibility

open CategoryTheory AlgebraicGeometry

universe u

variable {p : ℕ} [Fact p.Prime]
variable (B B' : Scheme.Crystalline.Base.{u} p)
variable (g : DividedPowerScheme.Hom B.dividedPowerScheme B'.dividedPowerScheme)
variable (hbase : g.base ≫ B'.toSpec = B.toSpec)
variable (f : B.source ⟶ B'.source)
variable (hf : f ≫ B'.sourceToClosed = B.sourceToClosed ≫ g.zeroFiberMap)

/- Remark 60.9.7 (Compatibilities)
The forward crystalline morphism and the base-induced small Zariski morphism commute
with the structure morphisms up to an invertible comparison of ringed topoi. -/

