/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.Composition
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Triple compactifications for derived étale lower shriek associativity

A compatible tower `(P_h, P_g, P_bar)` of compactifications for separated
finite-type morphisms `f : X ⟶ Y`, `g : Y ⟶ Z`, and `h : Z ⟶ T` of qcqs
schemes, together with the interiors `W ⊂ Ȳ` and `U ⊂ V ⊂ X̄` for
a triple composite, inducing four composition diagrams.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Compactification

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace etaleDerivedLowerShriek

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
variable [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
variable [IsSeparated g] [Scheme.Hom.FiniteType g]
variable [IsSeparated h] [Scheme.Hom.FiniteType h]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable [CompactSpace Z] [QuasiSeparatedSpace Z]
variable [CompactSpace T] [QuasiSeparatedSpace T]

/-- A compactification of `h : Z ⟶ T`, then of `g` over that ambient, then of
`X` over the resulting ambient, as in the construction of the associativity
square of `Rf_! ⋙ Rg_! ⋙ Rh_! ⟶ R(h ∘ g ∘ f)_!`. -/
structure AssocDiagram where
  /-- Compactification of `h : Z ⟶ T`. -/
  P_h : Of T (Over.mk h)
  /-- Compactification of `Y` over the ambient of `P_h`. -/
  P_g : Of P_h.obj.right.left (Over.mk (g ≫ Of.ι P_h))
  /-- Compactification of `X` over the ambient of `P_g`. -/
  P_bar : Of P_g.obj.right.left (Over.mk (X.hom ≫ Of.ι P_g))

namespace AssocDiagram

/-- Package three compatible compactifications as an associativity diagram. -/
def of (P_h : Of T (Over.mk h))
    (P_g : Of P_h.obj.right.left (Over.mk (g ≫ Of.ι P_h)))
    (P_bar : Of P_g.obj.right.left (Over.mk (X.hom ≫ Of.ι P_g))) :
    AssocDiagram X g h where
  P_h := P_h
  P_g := P_g
  P_bar := P_bar

variable (A : AssocDiagram X g h)

/-- The composition diagram for `g` then `h`, giving `γ_C`. -/
def compHG : CompDiagram (Over.mk g) h :=
  CompDiagram.of (Over.mk g) h A.P_h A.P_g

/-- The inverse image `W ⊂ Ȳ` of `Z` under `Ȳ ⟶ Z̄`. -/
def baseInterior : Scheme.{u} :=
  CompDiagram.interior (Over.mk g) h (compHG X g h A)

/-- Unfolding recovers the interior of `compHG`. -/
theorem baseInterior_eq :
    baseInterior X g h A = CompDiagram.interior (Over.mk g) h (compHG X g h A) :=
  rfl

/-- The open immersion `W ⟶ Ȳ`, base change of the interior of `P_h`. -/
def openBase : baseInterior X g h A ⟶ A.P_g.obj.right.left :=
  CompDiagram.openImmersion (Over.mk g) h (compHG X g h A)

/-- Unfolding recovers the open immersion of `compHG`. -/
theorem openBase_eq :
    openBase X g h A = CompDiagram.openImmersion (Over.mk g) h (compHG X g h A) :=
  rfl

/-- The inverse image `V ⊂ X̄` of `W` under `X̄ ⟶ Ȳ`. -/
def midInterior : Scheme.{u} :=
  pullback (openBase X g h A) A.P_bar.obj.right.hom

/-- The structure map `V ⟶ W`. -/
def toMidBase : midInterior X g h A ⟶ baseInterior X g h A :=
  pullback.fst (openBase X g h A) A.P_bar.obj.right.hom

/-- The open immersion `V ⟶ X̄`. -/
def openMid : midInterior X g h A ⟶ A.P_bar.obj.right.left :=
  pullback.snd (openBase X g h A) A.P_bar.obj.right.hom

/-- The compactification triangle of `P_bar` after composing with `Y ⟶ W`. -/
theorem ιMid_fac :
    (X.hom ≫ CompDiagram.ιInterior (h_f_separated := inferInstanceAs (IsSeparated g))
      (h_f_finiteType := inferInstanceAs (Scheme.Hom.FiniteType g))
      (h_X_compact := inferInstanceAs (CompactSpace Y))
      (h_X_quasiSeparated := inferInstanceAs (QuasiSeparatedSpace Y)) (Over.mk g) h (compHG X g h A)) ≫
        openBase X g h A =
      Of.ι A.P_bar ≫ A.P_bar.obj.right.hom :=
  (Category.assoc X.hom
      (CompDiagram.ιInterior (h_f_separated := inferInstanceAs (IsSeparated g))
      (h_f_finiteType := inferInstanceAs (Scheme.Hom.FiniteType g))
      (h_X_compact := inferInstanceAs (CompactSpace Y))
      (h_X_quasiSeparated := inferInstanceAs (QuasiSeparatedSpace Y)) (Over.mk g) h (compHG X g h A))
      (openBase X g h A)).trans
    ((congrArg (fun t ↦ X.hom ≫ t)
        (CompDiagram.ιInterior_comp_openImmersion (h_f_separated := inferInstanceAs (IsSeparated g))
      (h_f_finiteType := inferInstanceAs (Scheme.Hom.FiniteType g))
      (h_X_compact := inferInstanceAs (CompactSpace Y))
      (h_X_quasiSeparated := inferInstanceAs (QuasiSeparatedSpace Y)) (Over.mk g) h
          (compHG X g h A))).trans
      (Over.w A.P_bar.obj.hom).symm)

/-- The interior map `X ⟶ V` induced by the compactification of `X` over `Ȳ`. -/
def ιMid : X.left ⟶ midInterior X g h A :=
  pullback.lift
    (X.hom ≫ CompDiagram.ιInterior (h_f_separated := inferInstanceAs (IsSeparated g))
      (h_f_finiteType := inferInstanceAs (Scheme.Hom.FiniteType g))
      (h_X_compact := inferInstanceAs (CompactSpace Y))
      (h_X_quasiSeparated := inferInstanceAs (QuasiSeparatedSpace Y)) (Over.mk g) h (compHG X g h A))
    (Of.ι A.P_bar) (ιMid_fac X g h A)

/-- The triangle `X ⟶ V ⟶ W` recovers `X ⟶ Y ⟶ W`. -/
theorem ιMid_comp_toMidBase :
    ιMid X g h A ≫ toMidBase X g h A =
      X.hom ≫ CompDiagram.ιInterior (h_f_separated := inferInstanceAs (IsSeparated g))
      (h_f_finiteType := inferInstanceAs (Scheme.Hom.FiniteType g))
      (h_X_compact := inferInstanceAs (CompactSpace Y))
      (h_X_quasiSeparated := inferInstanceAs (QuasiSeparatedSpace Y)) (Over.mk g) h (compHG X g h A) :=
  pullback.lift_fst
    (X.hom ≫ CompDiagram.ιInterior (h_f_separated := inferInstanceAs (IsSeparated g))
      (h_f_finiteType := inferInstanceAs (Scheme.Hom.FiniteType g))
      (h_X_compact := inferInstanceAs (CompactSpace Y))
      (h_X_quasiSeparated := inferInstanceAs (QuasiSeparatedSpace Y)) (Over.mk g) h (compHG X g h A))
    (Of.ι A.P_bar) (ιMid_fac X g h A)

/-- The triangle `X ⟶ V ⟶ X̄` recovers the interior of `P_bar`. -/
theorem ιMid_comp_openMid :
    ιMid X g h A ≫ openMid X g h A = Of.ι A.P_bar :=
  pullback.lift_snd
    (X.hom ≫ CompDiagram.ιInterior (h_f_separated := inferInstanceAs (IsSeparated g))
      (h_f_finiteType := inferInstanceAs (Scheme.Hom.FiniteType g))
      (h_X_compact := inferInstanceAs (CompactSpace Y))
      (h_X_quasiSeparated := inferInstanceAs (QuasiSeparatedSpace Y)) (Over.mk g) h (compHG X g h A))
    (Of.ι A.P_bar) (ιMid_fac X g h A)

/-- The ambient of the compactification of `g ∘ h` is `Ȳ` over `T`. -/
theorem compositeBase_fac :
    Of.ι A.P_g ≫ (A.P_g.obj.right.hom ≫ A.P_h.obj.right.hom) = g ≫ h :=
  (Category.assoc (Of.ι A.P_g) A.P_g.obj.right.hom A.P_h.obj.right.hom).symm.trans
    ((congrArg (fun t ↦ t ≫ A.P_h.obj.right.hom) (Over.w A.P_g.obj.hom)).trans
      ((Category.assoc g (Of.ι A.P_h) A.P_h.obj.right.hom).trans
        (congrArg (fun t ↦ g ≫ t) (Over.w A.P_h.obj.hom))))

/-- The ambient of the compactification of `g ∘ f` over `Z̄` is `X̄`. -/
theorem compositeOverBase_fac :
    Of.ι A.P_bar ≫ (A.P_bar.obj.right.hom ≫ A.P_g.obj.right.hom) =
      (X.hom ≫ g) ≫ Of.ι A.P_h :=
  (Category.assoc (Of.ι A.P_bar) A.P_bar.obj.right.hom
      A.P_g.obj.right.hom).symm.trans
    ((congrArg (fun t ↦ t ≫ A.P_g.obj.right.hom) (Over.w A.P_bar.obj.hom)).trans
      ((Category.assoc X.hom (Of.ι A.P_g) A.P_g.obj.right.hom).trans
        ((congrArg (fun t ↦ X.hom ≫ t) (Over.w A.P_g.obj.hom)).trans
          (Category.assoc X.hom g (Of.ι A.P_h)).symm)))

/-- Commutativity witness for the pasting map `V ⟶ X̄ ×_{Z̄} Z`. -/
theorem midPasting_fac :
    (toMidBase X g h A ≫
          CompDiagram.toBase (Over.mk g) h (compHG X g h A)) ≫
        Of.ι A.P_h =
      openMid X g h A ≫ (A.P_bar.obj.right.hom ≫ A.P_g.obj.right.hom) :=
  (Category.assoc (toMidBase X g h A)
      (CompDiagram.toBase (Over.mk g) h (compHG X g h A)) (Of.ι A.P_h)).trans
    ((congrArg (fun t ↦ toMidBase X g h A ≫ t)
        (pullback.condition :
          CompDiagram.toBase (Over.mk g) h (compHG X g h A) ≫ Of.ι A.P_h =
            CompDiagram.openImmersion (Over.mk g) h (compHG X g h A) ≫
              A.P_g.obj.right.hom)).trans
      ((Category.assoc (toMidBase X g h A) (openBase X g h A)
          A.P_g.obj.right.hom).symm.trans
        ((congrArg (fun t ↦ t ≫ A.P_g.obj.right.hom)
            (pullback.condition :
              toMidBase X g h A ≫ openBase X g h A =
                openMid X g h A ≫ A.P_bar.obj.right.hom)).trans
          (Category.assoc (openMid X g h A) A.P_bar.obj.right.hom
            A.P_g.obj.right.hom))))

end AssocDiagram

end etaleDerivedLowerShriek
end AlgebraicGeometry.Scheme.Etale

end

/-! Pullback-pasting identification of the first interiors. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram

/-- Equality transport of a pullback cospan preserves its first projection. -/
private theorem pullbackCongrHom_first {C : Type*} [Category C] {P Q R : C}
    {f₁ f₂ : P ⟶ R} {g₁ g₂ : Q ⟶ R} [HasPullback f₁ g₁] [HasPullback f₂ g₂]
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).hom ≫ pullback.fst f₂ g₂ = pullback.fst f₁ g₁ := by
  subst f₂
  subst g₂
  simp [pullback.congrHom, pullback.map]

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [IsSeparated h] [Scheme.Hom.FiniteType h]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace T] [QuasiSeparatedSpace T]
  (A : AssocDiagram X g h)

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram
end

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram

/-- Equality transport of a pullback cospan preserves its second projection. -/
private theorem pullbackCongrHom_second {C : Type*} [Category C] {P Q R : C}
    {f₁ f₂ : P ⟶ R} {g₁ g₂ : Q ⟶ R} [HasPullback f₁ g₁] [HasPullback f₂ g₂]
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (pullback.congrHom hf hg).hom ≫ pullback.snd f₂ g₂ = pullback.snd f₁ g₁ := by
  subst f₂
  subst g₂
  simp [pullback.congrHom, pullback.map]

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [IsSeparated h] [Scheme.Hom.FiniteType h]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace T] [QuasiSeparatedSpace T]
  (A : AssocDiagram X g h)

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram
end

/-! The actual pullback-pasting identification between the A and B+C models. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [IsSeparated h] [Scheme.Hom.FiniteType h]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace T] [QuasiSeparatedSpace T]
  (A : AssocDiagram X g h)

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram
end

/-! Concrete geometric bridges for the distinct A+B and B+C codomains. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [IsSeparated h] [Scheme.Hom.FiniteType h]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace T] [QuasiSeparatedSpace T]
  (A : AssocDiagram X g h)

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram
end

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [IsSeparated h] [Scheme.Hom.FiniteType h]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace T] [QuasiSeparatedSpace T]
  (A : AssocDiagram X g h)

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram
end

@[expose] public section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [IsSeparated h] [Scheme.Hom.FiniteType h]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace T] [QuasiSeparatedSpace T] (A : AssocDiagram X g h)

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.AssocDiagram
end

@[expose] public section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification
noncomputable section
universe u v

namespace AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.CanonicalAssociativity

variable {Y Z T : Scheme.{u}} (X : Over Y) (g : Y ⟶ Z) (h : Z ⟶ T)
  [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
  [IsSeparated g] [Scheme.Hom.FiniteType g]
  [IsSeparated h] [Scheme.Hom.FiniteType h]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace T] [QuasiSeparatedSpace T] (A : AssocDiagram X g h)

end AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek.CanonicalAssociativity
end
