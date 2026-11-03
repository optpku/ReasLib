/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NoetherianAtSpecializations.Counterexample
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.NoetherianAtSpecializations

/- Example 35.32.2 (1): a scheme morphism has the property when every target point
specializing from an image point has a Noetherian stalk. -/

/- Example 35.32.2 (2): `NoetherianAtSpecializations` is étale local on the target. -/

/- Example 35.32.2 (3): `NoetherianAtSpecializations` is étale local on the source. -/

/- Example 35.32.2 (4): the square with top map `coprod.inl`, left map the identity,
bottom map `Counterexample.puncturedOpen.ι`, and right map `Counterexample.cover` commutes. -/

/- Example 35.32.2 (5): the right vertical map `Counterexample.cover` is surjective. -/

/- Example 35.32.2 (6): the right vertical map `Counterexample.cover` is étale. -/

/- Example 35.32.2 (7): inclusion of the locally Noetherian punctured open into the first
summand has `NoetherianAtSpecializations`. -/

/- Example 35.32.2 (8): the punctured-open immersion into the infinite-axis scheme does
not have `NoetherianAtSpecializations`. -/

end AlgebraicGeometry.NoetherianAtSpecializations
