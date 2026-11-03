/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PresentationComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# The represented-scheme direct-image square

Evaluation of direct image on an open is evaluation on its inverse image.
Here that map is an actual projection from the right-Kan-extension limit at
the scheme representing the inverse image open. Its adjoint gives the module
inverse-image comparison without equating differently presented objects.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open RingedSite.ToposHom
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}} {T Z : Over S}

/-- The scheme direct image evaluates at the same inverse image open. -/
def schemePushforwardSectionEquiv (t : T ⟶ Z) (M : T.left.Modules)
    (V : Z.left.Opens) :
    ((Scheme.Modules.pushforward t.left).obj M).val.obj (op V) ≃
      M.val.obj (op (t.left ⁻¹ᵁ V)) := Equiv.refl _

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
