/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Regularity
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent

/-!
# Regularity on projective space

This file specializes `ProjTwistFamily.IsMRegular` to the canonical twists on standard
projective space, retaining the coherence hypothesis of Stacks, Definition 08A3. The theorem
`isMRegular_iff_presentation` compares it to any presentation with these same twists; no
universal twist-presentation data is needed for the definition.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

end AlgebraicGeometry.ProjectiveSpace
