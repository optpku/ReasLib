/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Basic
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Preserves
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.BaseSections
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality
public import ReasLib.AlgebraicGeometry.Crystalline.DividedPowers
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Big
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.Sheafification
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Presheaf

/-!
# Open support and representables for crystalline comparison

A scheme map to the base factors through an open subscheme precisely when the
inverse image of that open is the whole source. The private constructions
express this as an equivalence for maps in the slice category. They also
construct the component on a presheaf of a transformation given on
representables, using the canonical colimit indexed by its category of elements
when the source functor is a left adjoint.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option maxHeartbeats 2000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline CrystallineCoefficients

noncomputable section

universe u

namespace CrystallineRingedGeometry

/-- A map to an open subscheme is supported on that open. -/
private def openMapSupport {S T : Scheme.{u}} (a : T ⟶ S) (V : S.Opens)
    (k : Over.mk a ⟶ Over.mk V.ι) : a ⁻¹ᵁ V = ⊤ :=
  (congrArg (fun b => b ⁻¹ᵁ V) k.w).symm.trans
    (congrArg (fun U => k.left ⁻¹ᵁ U) V.ι_preimage_self)

/-- A scheme map supported on an open factors through its open immersion. -/
private def supportToOpenMap {S T : Scheme.{u}} (a : T ⟶ S) (V : S.Opens)
    (q : a ⁻¹ᵁ V = ⊤) : Over.mk a ⟶ Over.mk V.ι :=
  Over.homMk (T.topIso.inv ≫ a.resLE V ⊤ q.ge)
    ((Category.assoc T.topIso.inv (a.resLE V ⊤ q.ge) V.ι).trans
      ((congrArg (fun b => T.topIso.inv ≫ b) (a.resLE_comp_ι q.ge)).trans
        ((Category.assoc T.topIso.inv (⊤ : T.Opens).ι a).symm.trans
          ((congrArg (fun b => b ≫ a) (Scheme.toIso_inv_ι T)).trans (Category.id_comp a)))))

/-- Maps over the base into an open subscheme identify with support on that open. -/
private def openSupportEquiv {S T : Scheme.{u}} (a : T ⟶ S) (V : S.Opens) :
    ULift.{u + 1} (Over.mk a ⟶ Over.mk V.ι) ≃ ULift.{u + 1} (PLift (a ⁻¹ᵁ V = ⊤)) where
  toFun k := ⟨⟨openMapSupport a V k.down⟩⟩
  invFun q := ⟨supportToOpenMap a V q.down.down⟩
  left_inv k := congrArg ULift.up (Over.OverMorphism.ext
    ((cancel_mono V.ι).mp ((supportToOpenMap a V (openMapSupport a V k.down)).w.trans k.down.w.symm)))
  right_inv _ := Subsingleton.elim _ _

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
  (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
  (hc : ∀ (V : S.affineOpens) (a : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen a))
      (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom)
  (x₀ : X ⟶ I.subscheme)

variable {p : ℕ} [Fact p.Prime]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (hpX : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

variable {S' X' : Scheme.{u}} (I' : S'.IdealSheafData)
  (γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V))
  (hc' : ∀ (V : S'.affineOpens) (a : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen a))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le a)).op).hom)
  (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
  (x'₀ : X' ⟶ I'.subscheme) (f : X ⟶ X')
  (g : DividedPowerSchemeHom I I' s s') (hf : f ≫ x'₀ = x₀ ≫ g.zeroFiberMap)
  (hpX' : ∀ U : X'.affineOpens, IsNilpotent (p : Γ(X', U)))
  (hγ : ∀ (V : S'.affineOpens) (W : S.affineOpens) (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
    (γ' V).IsDPMorphism (γ W) (g.base.appLE V W hVW).hom)

/-- Extension of a transformation on representables by the canonical colimit of elements. -/
private def representableColimitMap
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 2)} [Category.{u + 1} D]
    (F G : (Cᵒᵖ ⥤ Type (u + 1)) ⥤ D)
    {H : D ⥤ (Cᵒᵖ ⥤ Type (u + 1))} (adj : F ⊣ H)
    (e : uliftYoneda.{u + 1} ⋙ F ⟶ uliftYoneda.{u + 1} ⋙ G)
    (P : Cᵒᵖ ⥤ Type (u + 1)) : F.obj P ⟶ G.obj P :=
  let hF : PreservesColimit (Presheaf.functorToRepresentables.{u + 1} P) F :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  (@isColimitOfPreserves _ _ _ _ _ _ _ F _
    (Presheaf.colimitOfRepresentable.{u + 1} P) hF).desc
    { pt := G.obj P
      ι := Functor.whiskerLeft (CategoryOfElements.π P).leftOp e ≫
        (G.mapCocone (Presheaf.coconeOfRepresentable.{u + 1} P)).ι }

end CrystallineRingedGeometry
