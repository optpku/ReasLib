/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Words
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat.ModuleCat
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Free Graded-Algebra Presentations

This leaf packages a word-basis presentation of the underlying graded algebra
of a cochain differential graded algebra.
-/

noncomputable section

universe u v w x y

namespace CochainDGAlgebra.Free

variable {R : Type u} [CommRing R]

namespace Presentation

variable {A : CochainDGAlgebra.{u, v} R}

end Presentation

end CochainDGAlgebra.Free
