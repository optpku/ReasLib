/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left

/-!
# Products of Differential Graded Modules

Products of left and right modules over a fixed cochain differential graded algebra are
computed degreewise.  This leaf exposes the concrete products, their coordinate maps, and their
universal properties before registering the corresponding categorical products.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory CategoryTheory.Limits

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R}

namespace Product

variable {ι : Type v}

end Product

namespace Product

variable {ι : Type v}

end Product

end LeftDifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R}

namespace Product

variable {ι : Type v}

end Product

namespace Product

variable {ι : Type v}

end Product

end DifferentialGradedModule
