/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Supremum

/-!
# Supremum with a parameter-dependent perturbation

For an extended-real bifunction with a real perturbation depending only on
the parameter, the supremum over the product can be evaluated by first taking
the supremum of each section, adding the perturbation to that section's value,
and then taking the supremum over parameters.
-/

@[expose] public section

namespace Bifunction

variable {U X : Type*}

/-- A real perturbation term depending only on the first argument can be added after
taking the supremum over the second argument. -/
theorem iSup_prod_add_left (G : U → X → EReal) (a : U → ℝ) :
    (⨆ z : U × X, (a z.1 : EReal) + G z.1 z.2) =
      ⨆ u, (a u : EReal) + ⨆ x, G u x := by
  rw [iSup_prod]
  apply iSup_congr
  intro u
  simpa only [add_comm ((a u : ℝ) : EReal)] using iSup_addRightEReal (a u) (G u)

end Bifunction
