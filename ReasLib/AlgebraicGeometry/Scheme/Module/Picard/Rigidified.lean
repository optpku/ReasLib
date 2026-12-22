/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.CategoryTheory.Monoidal.Picard
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Base change for rigidified Picard theory

For a scheme `X` over a field `k`, a morphism `T' ⟶ T` of `k`-schemes induces
`baseChangeMap` from `X ×ₖ T'` to `X ×ₖ T`. A section of the structure map of
`X` induces `baseChangeSection`, a section of the projection `X ×ₖ T ⟶ T`
along which a line bundle can be rigidified.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RigidifiedPicard

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)

/-- The canonical morphism `X ×ₖ T' ⟶ X ×ₖ T` induced by `T' ⟶ T`. -/
noncomputable def baseChangeMap {T T' : Over (Spec (CommRingCat.of k))}
    (g : T' ⟶ T) : pullback X.hom T'.hom ⟶ pullback X.hom T.hom :=
  pullback.map X.hom T'.hom X.hom T.hom (𝟙 _) g.left (𝟙 _)
    (by simp) (by rw [Category.comp_id, g.w])

variable (σ : Spec (CommRingCat.of k) ⟶ X.left)
variable (hσ : σ ≫ X.hom = 𝟙 _)

/-- The section `T ⟶ X ×ₖ T` obtained by base change from `σ`. -/
noncomputable def baseChangeSection (T : Over (Spec (CommRingCat.of k))) :
    T.left ⟶ pullback X.hom T.hom :=
  pullback.lift (T.hom ≫ σ) (𝟙 T.left) (by simp [Category.assoc, hσ])

end AlgebraicGeometry.RigidifiedPicard
