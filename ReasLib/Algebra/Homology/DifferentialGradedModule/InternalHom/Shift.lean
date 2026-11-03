/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Shift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Endomorphism.Right
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left.Shift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded actions on shifted internal Hom

A left action on the source of a Hom complex induces a right action of the same algebra on the
internal Hom, while a right action induces a left action.  This file owns both constructions and
the first-variable shift isomorphism, with both handedness cases expressed through the canonical
right- and signed left-DG-module shifts.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex

namespace DifferentialGradedModule.InternalHom

variable {R : Type u} [CommRing R]

namespace OfLeft

namespace Action

end Action

end OfLeft

namespace OfRight

namespace Action

end Action

end OfRight

end DifferentialGradedModule.InternalHom
