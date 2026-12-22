/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.AssociatedGraded
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Conormal algebras on affine charts

For a scheme morphism and an affine open in its target, the section map to the
inverse image has kernel `I`. When the inverse image is affine and the section
map is surjective, `I` defines the resulting closed immersion on that chart.
The affine conormal algebra is the associated graded ring for the powers of `I`,
with degree-`n` piece `I^n / I^(n+1)`. The module also exposes the section map
induced by the unit of the sheaf pullback–pushforward adjunction.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry

/-- The kernel of the section map from an affine open of a scheme to its inverse image along
a scheme morphism.  For a closed affine immersion chart, this is its defining ideal. -/
abbrev immersionAffineConormalIdeal
    {X Z : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) : Ideal (Γ(X, U)) :=
  RingHom.ker (i.app U).hom

/-- The associated graded ring of the sectionwise kernel ideal on an affine chart. -/
abbrev immersionAffineConormalAlgebra
    {X Z : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) : Type u :=
  Ideal.AssociatedGraded.ring (immersionAffineConormalIdeal i U)

namespace Scheme.Hom.Conormal

variable {R : Type u} [CommRing R] (I : Ideal R)

end Scheme.Hom.Conormal

namespace Scheme.ConormalAlgebra

variable {X Z : Scheme.{u}}

/-- An affine chart for a morphism has affine inverse image and a surjective map on sections. -/
def IsAffineChart (i : Z ⟶ X) (U : X.affineOpens) : Prop :=
  IsAffineOpen (i ⁻¹ᵁ (U : X.Opens)) ∧
    Function.Surjective (i.app (U : X.Opens))

/-- The ring homomorphism from sections on an open to sections of the pulled-back structure
sheaf on its inverse image. -/
noncomputable def affinePullbackRingMap (i : Z ⟶ X) (U : X.affineOpens) :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
    X.sheaf).hom.app (Opposite.op (U : X.Opens))).hom

end Scheme.ConormalAlgebra

end AlgebraicGeometry
