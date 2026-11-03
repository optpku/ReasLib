/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Presentation
public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Flat Freely Presented Cochain Differential Graded Algebras

This leaf relates boundedness of the underlying cochain complex of a freely
presented cochain differential graded algebra to its K-flatness.
-/

noncomputable section

universe u v

namespace CochainDGAlgebra.Free

variable {R : Type u} [CommRing R]

namespace Presentation

end Presentation

end CochainDGAlgebra.Free
