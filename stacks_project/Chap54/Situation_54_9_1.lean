/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RationalSingularity.Situation

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

section

variable (A : Type u) [CommRing A] [IsDomain A] 
variable (X : Scheme.{u})  [IsModification f]
variable (hX : X.isNormal) (r : ℕ)

/- Situation 54.9.1 (1): `A` is a domain. -/

/- Situation 54.9.1 (2): `A` is a two-dimensional normal Nagata local ring defining a
rational singularity. -/

/- Situation 54.9.1 (3): `𝔪` is the maximal ideal of `A`. -/

/- Situation 54.9.1 (4): `κ` is the residue field of `A`. -/

/- Situation 54.9.1 (5): `S` is `Spec A`. -/

/- Situation 54.9.1 (6): `s` is the closed point of `S = Spec A`. -/

/- Situation 54.9.1 (7): `U` is the punctured spectrum `S \ {s}`. -/

/- Situation 54.9.1 (8): `f : X ⟶ S` is a modification. -/

/- Situation 54.9.1 (9): `X` is normal. -/

/- Situation 54.9.1 (10): `C₁, …, Cᵣ` enumerate the irreducible components of the special
fibre `X_s`. -/

end
