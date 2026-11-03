/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Numerical.Immersion
import StacksCheckRecall

/-! # Remark 108.5.9 (Numerical invariants)

The numerical Quot locus is the pullback of the numerical coherent-sheaf substack.
It is an algebraic space, and its inclusion is flat and closed. The three
independent openness conditions are finite indexing, a locally Noetherian base,
and the family of all integral powers of an invertible module.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}
variable (f : X ⟶ B) [FinitePresentation f] [Separated f]
variable   {I : Type u}
variable  (P : I → ℤ) 

/- Remark 108.5.9 (Numerical invariants) (1) -/

/- Remark 108.5.9 (Numerical invariants) (2) -/

/- Remark 108.5.9 (Numerical invariants) (3) -/

/- Remark 108.5.9 (Numerical invariants) (4) -/

/- Remark 108.5.9 (Numerical invariants) (5) -/

/- Remark 108.5.9 (Numerical invariants) (6) -/

section FiniteIndex

variable [Finite I]

/- Remark 108.5.9 (Numerical invariants) (7) -/

end FiniteIndex

section NoetherianBase

variable [AlgebraicSpace.IsLocallyNoetherian B]

/- Remark 108.5.9 (Numerical invariants) (8) -/

end NoetherianBase

variable   (Pℤ : ℤ → ℤ)

/- Remark 108.5.9 (Numerical invariants) (9) -/

end AlgebraicGeometry.AlgebraicSpace.Quot
