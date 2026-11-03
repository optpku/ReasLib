/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Abelian
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP

/-!
# Finite Property-P Filtrations

This leaf owns finite property-P filtrations, finite-cell filtrations, and chosen finite-summand
subfiltrations.  All submodules, comparison maps, retained summands, and degree identifications are
explicit data; only compatibility laws are propositions.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped DifferentialGradedModule

namespace DifferentialGradedModule.PropertyP

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace FiniteCell

end FiniteCell

namespace HasFiniteCellFiltration

end HasFiniteCellFiltration

namespace FiniteSubfiltration

end FiniteSubfiltration

end DifferentialGradedModule.PropertyP
