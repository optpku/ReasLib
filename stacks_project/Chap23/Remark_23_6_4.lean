/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Family
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Family
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

/-!
# Indexed exterior or divided-power generators

The reusable graded owner is a relative family extension in one fixed degree. It keeps the base
inclusion, all homogeneous generators, the divided-power relative mapping property, and
finite-subset descent in one object. The chain-DGA companion adds the attaching differentials and
forgets to this graded presentation. Thus odd exterior behavior and even divided-power behavior are
consequences of the parity of the common degree, rather than two unrelated ungraded models.
-/

universe u v w

namespace DividedPowerGradedAlgebra.Adjoin

variable {R : Type u} [CommRing R]
variable  (d : ℕ+) (J : Type w) [Small.{v} J]

/- Remark 23.6.4 (0F4I): a possibly infinite family of homogeneous generators in one fixed
positive degree has a graded divided-power extension with the relative mapping property. -/

/- Remark 23.6.4 (0F4I), directed-colimit clause: the full indexed graded extension has the
universal property of the compatible system of its finite-subset extensions. -/

/- The graded owner exposes the reusable presentation and finite-subset descent data. -/

end DividedPowerGradedAlgebra.Adjoin

namespace DividedPowerChainAlgebra.Adjoin

variable {R : Type u} [CommRing R]
variable  (d : ℕ+) (J : Type w) [Small.{v} J]

/- Chain-DGA companion: the same family owner retains the prescribed attaching differentials, while
the graded facade above is the source-level reusable colimit API. -/

/- The chain-DGA finite-subset colimit is retained as a differential companion. -/

/- Forgetting the differential exposes the source-level graded adjoining-family object. -/

/- The family owner exposes the differential equation and the complete relative mapping property. -/

/- Finite-subset transition maps and the descended morphism are explicit reusable data. -/

/- In odd degree, strict graded commutativity makes every indexed generator exterior. -/

end DividedPowerChainAlgebra.Adjoin
