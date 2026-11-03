/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.Numerical.Immersion
import StacksCheckRecall

/-!
# Remark 108.10.4 (Numerical invariants)

The numerical relative-Hom locus is the intersection with the numerical Hilbert
locus. Its canonical inclusion is flat and closed, and is also open for a finite
index type, a locally Noetherian base, or all integral powers of an invertible
module. The latter specialization is `morNumericalHilbert`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {Y B X : AlgebraicSpace S}

/- Remark 108.10.4 (Numerical invariants) (1) -/

/- Remark 108.10.4 (Numerical invariants) (2) -/

/- Remark 108.10.4 (Numerical invariants) (3) -/

/- Remark 108.10.4 (Numerical invariants) (4) -/

/- Remark 108.10.4 (Numerical invariants) (5) -/

/- Remark 108.10.4 (Numerical invariants) (6) -/

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
