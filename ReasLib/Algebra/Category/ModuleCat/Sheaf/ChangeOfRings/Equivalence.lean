/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Restriction of scalars along an isomorphism of ring sheaves

On each object of the site, the ring homomorphism induced by a sheaf isomorphism
followed by the one induced by its inverse is the identity. This identifies the
composite coefficient map for the corresponding round trip of scalar restrictions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}}

/-- The actual forward and backward coefficient maps compose to the identity. -/
theorem restrictScalarsRoundTrip_ringHom_comp (e : R ≅ S) (U : Cᵒᵖ) :
    RingHom.id (R.obj.obj U) = (e.inv.hom.app U).hom.comp (e.hom.hom.app U).hom := by
  have h := NatTrans.congr_app (congrArg (fun f ↦ f.hom) e.hom_inv_id) U
  exact (congrArg RingCat.Hom.hom h).symm

end SheafOfModules.ChangeOfRings

end
