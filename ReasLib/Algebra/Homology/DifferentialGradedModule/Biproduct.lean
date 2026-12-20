/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Transport

/-!
# Binary Biproducts of Differential Graded Modules

Right differential graded modules over a fixed differential graded algebra have canonical
binary biproducts, computed degreewise on products of modules.  This leaf keeps the concrete
object and its coordinate maps visible before registering the corresponding categorical
instance.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

/-- Transport between degrees commutes with taking the two coordinates. -/
private theorem biproduct_cast {M N : ℤ → Type v} {p q : ℤ} (h : p = q)
    (hMN : (M p × N p) = (M q × N q)) (hM : M p = M q) (hN : N p = N q)
    (x : M p × N p) : cast hMN x = (cast hM x.1, cast hN x.2) := by
  subst q
  rfl

namespace Biprod

end Biprod

namespace Biprod

end Biprod

end DifferentialGradedModule
