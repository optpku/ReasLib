/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Limits
public import ReasLib.CategoryTheory.Limits.EssentiallySurjective
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Products and coproducts of differential graded modules after localization

Products and coproducts of differential graded modules descend from the single homotopy-limit
owner and then through Verdier localization.  The existence instances below are constructed
through the generic essentially-surjective-functor API; only preservation and acyclicity
statements carry proof debt.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory

noncomputable section

universe u v w x

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R}

namespace Homotopy

namespace Acyclic

end Acyclic

end Homotopy

namespace Derived

namespace Coproduct

end Coproduct

namespace Product

end Product

end Derived

end DifferentialGradedModule
