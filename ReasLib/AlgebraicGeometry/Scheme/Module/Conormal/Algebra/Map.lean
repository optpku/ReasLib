/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Affine

/-!
# Pullback maps of conormal algebras

A commutative square of scheme morphisms induces degreewise maps on the associated graded
algebras of the kernel ideals.  After sheafification and adjunction these maps assemble into a
canonical homomorphism from the pulled-back conormal algebra.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u

namespace AlgebraicGeometry.Scheme.ConormalAlgebra

variable {Z X Z' X' : Scheme.{u}}
variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}

/-- The square of underlying morphisms of sheafed spaces associated to a square of schemes. -/
def sheafSquare (sq : CommSq f i i' g) :
    CommSq f.toShHom i.toShHom i'.toShHom g.toShHom :=
  ⟨by
    rw [← LocallyRingedSpace.comp_toShHom, ← LocallyRingedSpace.comp_toShHom,
      ← Scheme.Hom.comp_toLRSHom, ← Scheme.Hom.comp_toLRSHom, sq.w]⟩

/-- The middle structure-sheaf morphism obtained by adjunction from a square of schemes. -/
noncomputable def structureMiddle (sq : CommSq f i i' g) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction
    CommRingCat.{u} f.base).homEquiv _ _)
    ((RingedSpace.Hom.StructureSheaf.compIso f.toShHom i'.toShHom).hom ≫
      (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
        (congrArg (fun k : Z.toSheafedSpace ⟶ X'.toSheafedSpace ↦ k.hom.base)
          (sheafSquare sq).w)).hom.app X'.sheaf ≫
      (RingedSpace.Hom.StructureSheaf.compIso i.toShHom g.toShHom).inv ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} i.base).map
        (RingedSpace.Hom.inverseImageStructureSheafHomComm g.toShHom))

/-- The structure-sheaf map into the pushforward along the upper horizontal morphism. -/
noncomputable def structureTarget :
    Z'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj Z.sheaf :=
  RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom

/-- The extension-of-scalars unit used on the target associated graded component. -/
noncomputable def mapExtendUnit (n : ℕ) (U : (Opens Z')ᵒᵖ) :=
  (ModuleCat.extendRestrictScalarsAdj
    ((RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom).hom.app
      ((Opens.map f.base).op.obj U)).hom).unit.app
    (KernelIdeal.AssociatedGraded.gradeObj
      (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) n
      ((Opens.map f.base).op.obj U))

/-- The lower homogeneous grade after extension to the lower structure sheaf. -/
noncomputable def mapExtendedGrade (n : ℕ) (U : (Opens Z')ᵒᵖ) :=
  (ModuleCat.extendScalars
    ((RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom).hom.app
      ((Opens.map f.base).op.obj U)).hom).obj
    (KernelIdeal.AssociatedGraded.gradeObj
      (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) n
      ((Opens.map f.base).op.obj U))

end AlgebraicGeometry.Scheme.ConormalAlgebra

namespace AlgebraicGeometry

variable {Z X Z' X' : Scheme.{u}}
variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}

/-- On affine charts in a commutative square, the ambient section-ring map carries the kernel
ideal of the upper immersion into the kernel ideal of the lower immersion. -/
theorem immersionAffineConormalIdeal_le_comap
    (sq : CommSq f i i' g)
    (U : X.affineOpens) (U' : X'.affineOpens)
    (e : (U : X.Opens) ≤ g ⁻¹ᵁ (U' : X'.Opens)) :
    immersionAffineConormalIdeal i' (U' : X'.Opens) ≤
      Ideal.comap ((g.appLE (U' : X'.Opens) (U : X.Opens) e).hom)
        (immersionAffineConormalIdeal i (U : X.Opens)) := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [Ideal.mem_comap, RingHom.mem_ker]
  have eig : i ⁻¹ᵁ (U : X.Opens) ≤ (i ≫ g) ⁻¹ᵁ (U' : X'.Opens) := by
    intro z hz
    exact e hz
  have efg : i ⁻¹ᵁ (U : X.Opens) ≤ (f ≫ i') ⁻¹ᵁ (U' : X'.Opens) := by
    intro z hz
    change (f ≫ i').base z ∈ (U' : X'.Opens)
    rw [sq.w]
    exact e hz
  have happ :
      i'.app (U' : X'.Opens) ≫
          f.appLE (i' ⁻¹ᵁ (U' : X'.Opens)) (i ⁻¹ᵁ (U : X.Opens)) efg =
        g.appLE (U' : X'.Opens) (U : X.Opens) e ≫
          i.appLE (U : X.Opens) (i ⁻¹ᵁ (U : X.Opens)) le_rfl := by
    calc
      i'.app (U' : X'.Opens) ≫
          f.appLE (i' ⁻¹ᵁ (U' : X'.Opens)) (i ⁻¹ᵁ (U : X.Opens)) efg =
        (f ≫ i').appLE (U' : X'.Opens) (i ⁻¹ᵁ (U : X.Opens)) efg := by
          symm
          simpa using Scheme.Hom.comp_appLE f i' (U' : X'.Opens)
            (i ⁻¹ᵁ (U : X.Opens)) efg
      _ = (i ≫ g).appLE (U' : X'.Opens) (i ⁻¹ᵁ (U : X.Opens)) eig := by
        simpa [sq.w]
      _ = g.appLE (U' : X'.Opens) (U : X.Opens) e ≫
          i.appLE (U : X.Opens) (i ⁻¹ᵁ (U : X.Opens)) le_rfl := by
        simpa using (Scheme.Hom.appLE_comp_appLE i g (U' : X'.Opens)
          (U : X.Opens) (i ⁻¹ᵁ (U : X.Opens)) e le_rfl).symm
  have happx := congrArg (fun phi ↦ phi.hom x) happ
  have hzero :
      (f.appLE (i' ⁻¹ᵁ (U' : X'.Opens)) (i ⁻¹ᵁ (U : X.Opens)) efg).hom
          ((i'.app (U' : X'.Opens)).hom x) = 0 := by
    simpa [hx]
  have hrewrite :
      (i.appLE (U : X.Opens) (i ⁻¹ᵁ (U : X.Opens)) le_rfl).hom
          ((g.appLE (U' : X'.Opens) (U : X.Opens) e).hom x) =
        (f.appLE (i' ⁻¹ᵁ (U' : X'.Opens)) (i ⁻¹ᵁ (U : X.Opens)) efg).hom
          ((i'.app (U' : X'.Opens)).hom x) := by
    simpa [CommRingCat.hom_comp, RingHom.comp_apply] using happx.symm
  have hfinal :
      (i.appLE (U : X.Opens) (i ⁻¹ᵁ (U : X.Opens)) le_rfl).hom
          ((g.appLE (U' : X'.Opens) (U : X.Opens) e).hom x) = 0 :=
    hrewrite.trans hzero
  simpa [Scheme.Hom.appLE_eq_app] using hfinal

end AlgebraicGeometry
