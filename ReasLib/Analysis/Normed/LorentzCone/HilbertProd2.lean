/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Normed.LorentzCone
public import ReasLib.Analysis.InnerProductSpace.ProdL2

/-!
# Lorentz energy on a two-coordinate Hilbert product

This module develops completed-square identities for the
Lorentz energy on `HilbertProd2`.
-/

public section

universe u

namespace Lorentz

/-- The completed-square expression is the Lorentz energy of the corresponding
`HilbertProd2` coordinates. -/
theorem neg_norm_sq_add_mul_eq_energy {H : Type u} [NormedAddCommGroup H]
    (v : H) (s t : ℝ) :
    -(‖v‖ ^ 2) + t * s =
      energy ((t + s) / 2, HilbertProd2.mk v ((t - s) / 2)) := by
  -- Compute the energy and product norm, then reuse the scalar completed-square identity.
  rw [energy_apply, HilbertProd2.norm_mk_sq]
  exact neg_norm_sq_add_mul_eq_sub_sq v s t

end Lorentz
