/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Amitsur.CosimplicialModule
public import ReasLib.Algebra.Category.ModuleCat.Descent.BaseExtension
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Cosimplicial

/-!
# Cartesian Amitsur modules from descent data

This file constructs the functor from module descent data to cartesian modules over the
Amitsur cosimplicial algebra and packages it as an equivalence of categories.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped ChangeOfRings TensorProduct

universe u

namespace Algebra.Amitsur.Descent

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The unique module component of canonical descent data along `R → A`. -/
abbrev component (D : ModuleCat.DescentData (Algebra.ofId R A).toRingHom) :
    ModuleCat.{u} A :=
  D.obj PUnit.unit

/-- The degree-`Δ` scalar extension of the unique module component of canonical descent data
along the vertex `i`. -/
noncomputable abbrev termAt
    (D : ModuleCat.DescentData (Algebra.ofId R A).toRingHom)
    (Δ : SimplexCategory) (i : Fin (Δ.len + 1)) :
    ModuleCat.{u} ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) :=
  (ModuleCat.extendScalars (Algebra.Amitsur.vertex R A Δ i)).obj (component D)

/-- A ring map out of an Amitsur degree, determined by compatible values on the vertices. -/
noncomputable def vertexDesc (Δ : SimplexCategory) {B : Type u} [CommRing B] (r : R →+* B)
    (a : Fin (Δ.len + 1) → (A →+* B)) (ha : ∀ j, (a j).comp (algebraMap R A) = r) :
    (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ →+* B :=
  -- Local instance justification (noncanonical choice): the supplied map `r` determines the
  -- target algebra for the wide-pushout universal property.
  letI : Algebra R B := r.toAlgebra
  (Limits.WidePushout.desc
    (arrows := fun _ : Fin (Δ.len + 1) ↦ CommAlgCat.ofHom (Algebra.ofId R A))
    (CommAlgCat.ofHom (Algebra.ofId R B))
    (fun j ↦ CommAlgCat.ofHom
      { toRingHom := a j
        commutes' := fun x ↦ congrArg (fun g : R →+* B ↦ g x) (ha j) })
    (fun _ ↦ CommAlgCat.hom_ext (Subsingleton.elim _ _))).hom.toRingHom

/-- The inverse `A₀ → A` of the unique vertex of the degree-zero Amitsur ring. -/
noncomputable def degreeZeroToBase :
    (Algebra.Amitsur.cosimplicialCommRing R A).obj (SimplexCategory.mk 0) →+* A :=
  vertexDesc (SimplexCategory.mk 0) (algebraMap R A) (fun _ ↦ RingHom.id A)
    (fun _ ↦ RingHom.id_comp _)

/-- The ring map of the coface `[0] → [n]` selecting the vertex `j`. -/
noncomputable abbrev coface (Δ : SimplexCategory) (j : Fin (Δ.len + 1)) :
    (Algebra.Amitsur.cosimplicialCommRing R A).obj (SimplexCategory.mk 0) →+*
      (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ :=
  ((Algebra.Amitsur.cosimplicialCommRing R A).map
    (SimplexCategory.const (SimplexCategory.mk 0) Δ j)).hom

/-- The degree-zero term of a cartesian Amitsur module. -/
abbrev degreeZero
    (M : CosimplicialAlgebra.CartesianModule (Algebra.Amitsur.cosimplicialAlgebra R A)) :
    ModuleCat.{u} ((Algebra.Amitsur.cosimplicialCommRing R A).obj (SimplexCategory.mk 0)) :=
  CosimplicialAlgebra.Module.eval M.obj (SimplexCategory.mk 0)

/-- The `A`-module underlying the descent datum of a cartesian Amitsur module: its degree-zero
term transported along `A₀ ≅ A`. -/
noncomputable abbrev descentComponent
    (M : CosimplicialAlgebra.CartesianModule (Algebra.Amitsur.cosimplicialAlgebra R A)) :
    ModuleCat.{u} A :=
  (ModuleCat.extendScalars degreeZeroToBase).obj (degreeZero M)

/-- The ring map out of the degree-one Amitsur ring with vertex values `a₁` and `a₂`. -/
noncomputable abbrev pairDesc {B : Type u} [CommRing B] (r : R →+* B) (a₁ a₂ : A →+* B)
    (h₁ : a₁.comp (algebraMap R A) = r) (h₂ : a₂.comp (algebraMap R A) = r) :
    (Algebra.Amitsur.cosimplicialCommRing R A).obj (SimplexCategory.mk 1) →+* B :=
  vertexDesc (SimplexCategory.mk 1) r ![a₁, a₂]
    (Fin.cases (motive := fun j ↦ (![a₁, a₂] j).comp (algebraMap R A) = r) h₁
      (fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim _ _; exact h₂))

end Algebra.Amitsur.Descent
