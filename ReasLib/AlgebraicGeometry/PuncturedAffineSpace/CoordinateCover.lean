/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace
import Mathlib.Tactic.CrossRefAttribute

/-!
# The coordinate cover of punctured affine space

The coordinate basic opens and their cover belong to punctured affine space itself. Projective
maps and matrix-row constructions can therefore share this owner without depending on one
another.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace

variable (ι : Type u) (k : Type u) [CommRing k]

/-- The `i`-th affine coordinate restricted to punctured affine space. -/
@[stacks 01KX "coordinate on punctured affine space"]
noncomputable abbrev coordinateOnPuncture (i : ι) :
    Γ((puncturedOpen ι k).toScheme, ⊤) :=
  Scheme.Γ.map (puncturedOpen ι k).ι.op (coordinateSection ι k i)

/-- The basic open of punctured affine space on which coordinate `i` is invertible. -/
@[stacks 01KX "coordinate open of punctured affine space"]
abbrev coordinateOpen (i : ι) : ((puncturedOpen ι k).toScheme).Opens :=
  (puncturedOpen ι k).toScheme.basicOpen (coordinateOnPuncture ι k i)

end AlgebraicGeometry.PuncturedAffineSpace
