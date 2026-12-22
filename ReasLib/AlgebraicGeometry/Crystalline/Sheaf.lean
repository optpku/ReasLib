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
public import Mathlib.Topology.Sheaves.Functors

/-!
# Sheaves on crystalline thickenings

Given a functor from a crystalline category to schemes that sends each object
to its thickening, a `CrystallineSheaf` assigns a sheaf of sets on the Zariski
space of each thickening. For a morphism of thickenings, the comparison map
goes from the inverse image of the target sheaf to the source sheaf. The
definition allows arbitrary comparison maps, with no coherence or invertibility
conditions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u v

noncomputable section

/-- Inverse image of a Type-valued Zariski sheaf along the underlying continuous map of a
thickening morphism. -/
def crystallineInverseImage (C : Type v) [Category C]
    (thickening : C ⥤ Scheme.{u}) {A B : C} (f : A ⟶ B) :
    TopCat.Sheaf (Type u) (thickening.obj B).toTopCat ⥤
      TopCat.Sheaf (Type u) (thickening.obj A).toTopCat :=
  TopCat.Sheaf.pullback (Type u) (thickening.map f).base

/-- A family of sheaves on thickening schemes with chosen comparison maps, without
coherence or invertibility conditions. -/
structure CrystallineSheaf (C : Type v) [Category C]
    (thickening : C ⥤ Scheme.{u}) where
  /-- The sheaf assigned to each object of the crystalline category. -/
  obj : ∀ A : C, TopCat.Sheaf (Type u) (thickening.obj A).toTopCat
  /-- The chosen comparison map from the pullback along a crystalline morphism. -/
  comparison : ∀ {A B : C} (f : A ⟶ B),
    (crystallineInverseImage C thickening f).obj (obj B) ⟶ obj A

/-- Construct a family of sheaves from its objectwise sheaves and chosen comparison maps. -/
def CrystallineSheaf.of {C : Type v} [Category C]
    (thickening : C ⥤ Scheme.{u})
    (obj : ∀ A : C, TopCat.Sheaf (Type u) (thickening.obj A).toTopCat)
    (comparison : ∀ {A B : C} (f : A ⟶ B),
      (crystallineInverseImage C thickening f).obj (obj B) ⟶ obj A) :
    CrystallineSheaf C thickening :=
  { obj, comparison }

namespace CrystallineSheaf

end CrystallineSheaf

namespace AlgebraicGeometry.Scheme.Crystalline.Sheaf

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (g : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
      (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

end AlgebraicGeometry.Scheme.Crystalline.Sheaf
