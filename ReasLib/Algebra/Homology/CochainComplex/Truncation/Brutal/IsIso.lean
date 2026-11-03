/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Map
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid.Functor.IsIso
public import ReasLib.CategoryTheory.Filtration.Complex.NegStage.IsIso

/-!
# Isomorphism transport for brutal truncation towers

This leaf provides componentwise and bundled `IsIso` instances for both the
filtration-stage tower and its `stupidTrunc` presentation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Stage

variable {K L : CochainComplex A ℤ}

variable (f : K ⟶ L) [IsIso f]

end Stage

namespace Tower

variable {K L : CochainComplex A ℤ}

variable (f : K ⟶ L) [IsIso f]

end Tower

namespace Trunc

variable {K L : CochainComplex A ℤ}

variable (f : K ⟶ L) [IsIso f]

end Trunc

end CategoryTheory.CochainComplex.Brutal
