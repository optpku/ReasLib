/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.Isomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Base change of compactifications

Given a cartesian square of scheme morphisms and a compactification of the
original morphism, this file forms the fibre product of the proper ambient
scheme with the new base. It constructs the induced map from the new interior
to that fibre product, verifies the cartesian square of interiors, and
constructs the induced maps between pulled-back ambients.

It also views the interior compactification of a composition diagram as a
compactification of the underlying scheme morphism.
-/

@[expose] public section

section
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {S S' W T Y Y' : C} (a : S' ⟶ S) (p : W ⟶ S) (q : T ⟶ W)

variable (j : Y ⟶ W) (b : Y' ⟶ Y) (j' : Y' ⟶ pullback a p)
  (h : j' ≫ pullback.snd a p = b ≫ j)

-- Local declaration justification (module visibility): allow this private concrete pullback
-- construction in the public ambient isomorphism without adding a public helper.
set_option backward.privateInPublic true in
/-- Identify the interior of the iterated ambient with the pullback of the old interior. -/
private def interiorAmbientIso :
    pullback j' (pullback.fst (pullback.snd a p) q) ≅
      pullback b (pullback.fst j q) :=
  pullbackRightPullbackFstIso (pullback.snd a p) q j' ≪≫
    pullback.congrHom h rfl ≪≫ (pullbackRightPullbackFstIso j q b).symm

@[reassoc (attr := simp)]
private theorem interiorAmbientIso_hom_fst :
    (interiorAmbientIso a p q j b j' h).hom ≫ pullback.fst b (pullback.fst j q) =
      pullback.fst j' (pullback.fst (pullback.snd a p) q) := by
  simp [interiorAmbientIso, pullback.congrHom_hom, Category.assoc,
    pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
private theorem interiorAmbientIso_hom_snd_snd :
    (interiorAmbientIso a p q j b j' h).hom ≫
        pullback.snd b (pullback.fst j q) ≫ pullback.snd j q =
      pullback.snd j' (pullback.fst (pullback.snd a p) q) ≫
        pullback.snd (pullback.snd a p) q := by
  simp [interiorAmbientIso, pullback.congrHom_hom, Category.assoc,
    pullback.map, pullback.lift_snd]

/-- The outer first projection and the innermost second projection determine a map. -/
private theorem nestedPullback_hom_ext {V : C}
    {s t : V ⟶ pullback b (pullback.fst j q)}
    (hf : s ≫ pullback.fst b (pullback.fst j q) =
      t ≫ pullback.fst b (pullback.fst j q))
    (hs : s ≫ pullback.snd b (pullback.fst j q) ≫ pullback.snd j q =
      t ≫ pullback.snd b (pullback.fst j q) ≫ pullback.snd j q) : s = t := by
  apply (cancel_mono (pullbackRightPullbackFstIso j q b).hom).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullbackRightPullbackFstIso_hom_fst] using hf
  · simpa only [Category.assoc, pullbackRightPullbackFstIso_hom_snd] using hs

end CategoryTheory.Limits

end
end

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Compactification

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace etaleDerivedLowerShriek

variable {X Y X' Y' : Scheme.{u}}

/-- The over-object for `f` has the same underlying morphism as `f`. -/
instance instIsSeparated_overMk (f : X ⟶ Y) [IsSeparated f] :
    IsSeparated (Over.mk f).hom :=
  inferInstanceAs (IsSeparated f)

/-- Quasi-compactness of `X` transfers to the source of `Over.mk f`. -/
instance instCompactSpace_overMk_left (f : X ⟶ Y) [CompactSpace X] :
    CompactSpace (Over.mk f).left :=
  inferInstanceAs (CompactSpace X)

/-- The interior immersion of a compactification is étale. -/
instance instEtale_ι (f : X ⟶ Y) (P : Of Y (Over.mk f)) :
    Etale (Of.ι P) :=
  inferInstance

/-- Quasi-separatedness of `X` transfers to the source of `Over.mk f`. -/
instance instQuasiSeparatedSpace_overMk_left (f : X ⟶ Y)
    [QuasiSeparatedSpace X] :
    QuasiSeparatedSpace (Over.mk f).left :=
  inferInstanceAs (QuasiSeparatedSpace X)

/-- The ambient scheme `X̄'` of the base-changed compactification, the fibre
product of `g` and the structure map of `P`. -/
def ambient (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) : Scheme.{u} :=
  pullback g P.obj.right.hom

/-- The structure map `f̄' : X̄' ⟶ Y'` of the base-changed compactification. -/
def ambientToBase (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    ambient f g f' g' h_cart P ⟶ Y' :=
  pullback.fst g P.obj.right.hom

/-- The base change `ḡ' : X̄' ⟶ X̄` of the compactification ambient. -/
def ambientToSource (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    ambient f g f' g' h_cart P ⟶ P.obj.right.left :=
  pullback.snd g P.obj.right.hom

/-- The compactification triangle `j ≫ f̄ = f`. -/
theorem interior_triangle (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    Of.ι P ≫ P.obj.right.hom = f :=
  Over.w P.obj.hom

/-- The lift witness `f' ≫ g = (g' ≫ j) ≫ f̄` for the interior of the
base-changed compactification. -/
theorem interior_fac (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    (g' ≫ Of.ι P) ≫ P.obj.right.hom = f' ≫ g :=
  (Category.assoc g' (Of.ι P) P.obj.right.hom).symm.trans
    ((congrArg (fun h ↦ g' ≫ h)
        (interior_triangle f g f' g' h_cart P)).trans h_cart.w)

/-- The ambient square of the chosen compactification is the defining pullback
of `g` and `f̄`. -/
def ambient_isPullback (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    IsPullback (ambientToSource f g f' g' h_cart P)
      (ambientToBase f g f' g' h_cart P) P.obj.right.hom g :=
  (IsPullback.of_hasPullback g P.obj.right.hom).flip

/-- The interior immersion `j' : X' ⟶ X̄'` induced by the cartesian square and
the compactification triangle. -/
def interiorLift (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    X' ⟶ ambient f g f' g' h_cart P :=
  (ambient_isPullback f g f' g' h_cart P).lift (g' ≫ Of.ι P) f'
    (interior_fac f g f' g' h_cart P)

/-- The triangle `j' ≫ f̄' = f'`. -/
theorem interiorLift_comp_toBase (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    interiorLift f g f' g' h_cart P ≫ ambientToBase f g f' g' h_cart P = f' :=
  IsPullback.lift_snd (ambient_isPullback f g f' g' h_cart P) (g' ≫ Of.ι P) f'
    (interior_fac f g f' g' h_cart P)

/-- The triangle `j' ≫ ḡ' = g' ≫ j`. -/
theorem interiorLift_comp_toSource (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    interiorLift f g f' g' h_cart P ≫ ambientToSource f g f' g' h_cart P =
      g' ≫ Of.ι P :=
  IsPullback.lift_fst (ambient_isPullback f g f' g' h_cart P) (g' ≫ Of.ι P) f'
    (interior_fac f g f' g' h_cart P)

/-- The interior square of the compactification cube is cartesian. -/
theorem interior_isPullback (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (P : Of Y (Over.mk f)) :
    IsPullback g' (interiorLift f g f' g' h_cart P) (Of.ι P)
      (ambientToSource f g f' g' h_cart P) :=
  IsPullback.of_bot'
    ((interior_triangle f g f' g' h_cart P).symm ▸ h_cart)
    (ambient_isPullback f g f' g' h_cart P)

/-- The commutativity witness for the induced map of pulled-back ambients. -/
theorem ambientMapLift_fac (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) {P Q : Of Y (Over.mk f)}
    (φ : P ⟶ Q) :
    ambientToBase f g f' g' h_cart P ≫ g =
      (ambientToSource f g f' g' h_cart P ≫ Of.ambientMap φ) ≫
        Q.obj.right.hom :=
  ((pullback.condition :
        ambientToBase f g f' g' h_cart P ≫ g =
          ambientToSource f g f' g' h_cart P ≫ P.obj.right.hom).trans
    ((congrArg (fun h ↦ ambientToSource f g f' g' h_cart P ≫ h)
        (Of.ambientMap_comp_structure φ).symm).trans
      (Category.assoc (ambientToSource f g f' g' h_cart P) (Of.ambientMap φ)
        Q.obj.right.hom).symm))

/-- The scheme map of ambients `X̄'_P ⟶ X̄'_Q` induced by a morphism of
compactifications. -/
def ambientMapLift (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) {P Q : Of Y (Over.mk f)} (φ : P ⟶ Q) :
    ambient f g f' g' h_cart P ⟶ ambient f g f' g' h_cart Q :=
  pullback.lift (ambientToBase f g f' g' h_cart P)
    (ambientToSource f g f' g' h_cart P ≫ Of.ambientMap φ)
    (ambientMapLift_fac f g f' g' h_cart φ)

/-- The induced ambient map lies over `Y'`. -/
theorem ambientMapLift_comp_toBase (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) {P Q : Of Y (Over.mk f)}
    (φ : P ⟶ Q) :
    ambientMapLift f g f' g' h_cart φ ≫ ambientToBase f g f' g' h_cart Q =
      ambientToBase f g f' g' h_cart P :=
  pullback.lift_fst (ambientToBase f g f' g' h_cart P)
    (ambientToSource f g f' g' h_cart P ≫ Of.ambientMap φ)
    (ambientMapLift_fac f g f' g' h_cart φ)

/-- The induced ambient map lies over the original ambient map of `φ`. -/
theorem ambientMapLift_comp_toSource (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) {P Q : Of Y (Over.mk f)}
    (φ : P ⟶ Q) :
    ambientMapLift f g f' g' h_cart φ ≫ ambientToSource f g f' g' h_cart Q =
      ambientToSource f g f' g' h_cart P ≫ Of.ambientMap φ :=
  pullback.lift_snd (ambientToBase f g f' g' h_cart P)
    (ambientToSource f g f' g' h_cart P ≫ Of.ambientMap φ)
    (ambientMapLift_fac f g f' g' h_cart φ)

variable {Y Z : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z)
variable {X' Y' Z' : Scheme.{u}}

end etaleDerivedLowerShriek
end AlgebraicGeometry.Scheme.Etale
end

noncomputable section
namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek

variable {Y Z : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  (C : CompDiagram X g) {X' Y' Z' : Scheme.{u}}
  (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (a : Z' ⟶ Z) (b : Y' ⟶ Y) (c : X' ⟶ X.left)
  (h_upper : IsPullback c f' X.hom b) (h_lower : IsPullback b g' g a)
  [IsSeparated f'] [Scheme.Hom.FiniteType f']
  [IsSeparated g'] [Scheme.Hom.FiniteType g']
  [CompactSpace X'] [QuasiSeparatedSpace X']
  [CompactSpace Y'] [QuasiSeparatedSpace Y']
  [CompactSpace Z'] [QuasiSeparatedSpace Z']

/-- The interior compactification written over the morphism `X.hom`. -/
def ofInteriorHom : Of Y (Over.mk X.hom) :=
  @Of.mk Y (Over.mk X.hom) (Over.mk (CompDiagram.toBase X g C))
    (Over.homMk (CompDiagram.ιInterior X g C) (CompDiagram.ιInterior_comp_toBase X g C))
    (CompDiagram.isOpenImmersion_ιInterior X g C)
    (CompDiagram.quasiCompact_ιInterior X g C)
    (CompDiagram.isProper_toBase X g C)

/-- The fixed-interior view preserves the interior immersion of the composition diagram. -/
theorem ofInteriorHom_ι : Of.ι (ofInteriorHom X g C) = CompDiagram.ιInterior X g C := rfl
/-- The fixed-interior view preserves the structure morphism of the composition diagram. -/
theorem ofInteriorHom_hom :
    (ofInteriorHom X g C).obj.right.hom = CompDiagram.toBase X g C := rfl

-- Local declaration justification (module visibility): expose the private pullback transport
-- only in the explicit geometric isomorphism that uses it.

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek
end
end
