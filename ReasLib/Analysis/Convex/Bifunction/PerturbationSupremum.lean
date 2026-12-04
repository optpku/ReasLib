module

public import ReasLib.Data.EReal.Supremum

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
