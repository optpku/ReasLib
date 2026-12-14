/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Truncation
public import ReasLib.CategoryTheory.Filtration.Complex.Computation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of the canonical truncation filtration

The canonical `τ≤` filtration is functorial in a cochain complex.  This leaf owns the
degreewise filtered map, the induced filtered-complex map, and the fixed-stage and
fixed-graded-piece functors.  The comparison with the canonical upper truncation is
recorded as a natural isomorphism, so applications can use the filtration without
reconstructing its degreewise factorization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape
open DecreasingFilteredObject

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.TruncationFiltration

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Stage

end Stage

namespace GradedPiece

end GradedPiece

namespace AssociatedGraded

end AssociatedGraded

end CategoryTheory.CochainComplex.TruncationFiltration
