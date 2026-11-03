/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Retraction
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials.Composition
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Sections
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Differentials

/-!
# Splittings of conormal sequences

Retractions of an immersion over a base split its canonical conormal-differentials complex.
The same condition on target-open neighborhoods gives a local splitting, and a section makes
the canonical conormal map an isomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal.Differentials

variable {Z X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Conormal.Differentials
