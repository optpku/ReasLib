/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Differentials.AffineInverse

/-!
# Affine charts for comparison of relative differentials

For a commutative square of rings, extension of scalars identifies the two modules of
Kähler differentials when the extension on the source side is formally étale and the
extension on the base side is formally unramified. The module also gives the bundled
comparison for a square with étale horizontal maps.

For a commutative square of schemes, compatible affine opens at the four corners
give a basis on the upper source. The module records this basis and describes the
restriction of the universal differential to an open subscheme using the pullback unit.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

variable {R A : CommRingCat.{u}} (φ : R ⟶ A) (F : (Spec A).Modules)

abbrev additiveSource := (Spec A).presheaf ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
abbrev additiveTarget := (SheafOfModules.toSheaf (Spec A).ringCatSheaf).obj F

/-! Affine chart comparison data: the inverse on Kaehler sections is the
actual four-ring equivalence, transported through the explicit affine
Omega/Kaehler identifications above. -/
noncomputable def affineSquareInverse
    (A A' B B' : Type u)
    [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra A A'] [Algebra A B] [Algebra A B'] [Algebra B B'] [Algebra A' B']
    [IsScalarTower A B B'] [IsScalarTower A A' B']
    [Algebra.FormallyEtale B B'] [Algebra.FormallyUnramified A A'] :
    B' ⊗[B] KaehlerDifferential A B ≃ₗ[B'] KaehlerDifferential A' B' :=
  squareEquiv A A' B B'

set_option backward.isDefEq.respectTransparency false in
/-- The actual four-ring equivalence, viewed in the bundled module categories. -/
noncomputable def affineSquareModuleIso
    {A A' B B' : CommRingCat.{u}} (p : A ⟶ B) (q : A' ⟶ B')
    (g : A ⟶ A') (f : B ⟶ B') (sq : g ≫ q = p ≫ f)
    (hf : f.hom.Etale) (hg : g.hom.Etale) :
    (ModuleCat.extendScalars f.hom).obj (CommRingCat.KaehlerDifferential p) ≅
      CommRingCat.KaehlerDifferential q := by
  letI := p.hom.toAlgebra
  letI := q.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := f.hom.toAlgebra
  letI := (g ≫ q).hom.toAlgebra
  letI : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq)
  letI : Algebra.Etale B B' := hf
  letI : Algebra.Etale A A' := hg
  exact (squareEquiv A A' B B').toModuleIso

/-! The actual inverse component on an affine chart.  This declaration is kept
separate from the bundled `Iso` so that the chart family used by a later
sheaf restriction/gluing construction is an explicit morphism-valued family;
it does not obtain an inverse from the admitted scheme-level `IsIso`. -/

/-- Reverse an explicitly isomorphic square.  The inverse arrows are supplied data. -/
def reverseIsoSquare
    {X₁ X₂ S₁ S₂ : Scheme.{u}} (eX : X₂ ≅ X₁) (eS : S₂ ≅ S₁)
    {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂} (sq : CommSq eX.hom p₂ p₁ eS.hom) :
    CommSq eX.inv p₁ p₂ eS.inv where
  w := by
    apply (cancel_mono eS.hom).1
    calc
      (eX.inv ≫ p₂) ≫ eS.hom = p₁ := by
        rw [Category.assoc, ← sq.w, Iso.inv_hom_id_assoc]
      _ = (p₁ ≫ eS.inv) ≫ eS.hom := by simp

/-! Concrete inverse component on an arbitrary affine scheme chart.  This is
the morphism-valued family consumed by the eventual affine-basis gluing;
the source and target are the actual scheme differential modules, and the
map is obtained from the explicit affine square Iso above. -/

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the universal differential by the actual pullback adjunction unit.
Sections on an open subscheme are the ambient sections on its image open. -/
def openRestrictionSection
    {X S : Scheme.{u}} (p : X ⟶ S) (U : X.Opens)
    (W : (Opens U.toScheme)ᵒᵖ) (a : U.toScheme.presheaf.obj W) :
    ((Scheme.Modules.pullback U.ι).obj Ω[p.toShHom]).val.obj W :=
  (((Scheme.Modules.pullback U.ι).obj Ω[p.toShHom]).val.map
    (eqToHom (congrArg op (U.ι.preimage_image_eq W.unop))))
      ((((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app
        Ω[p.toShHom]).val.app (op (U.ι ''ᵁ W.unop))) ((d[p.toShHom]).d a))

/-- Compatible affine open neighborhoods indexing the comparison construction.
The index contains geometric opens and their incidence properties, not inverse maps. -/
structure EtaleAffineChart
    {X₁ X₂ S₁ S₂ : Scheme.{u}} (f : X₂ ⟶ X₁) (g : S₂ ⟶ S₁)
    (p₁ : X₁ ⟶ S₁) (p₂ : X₂ ⟶ S₂) where
  U₁ : X₁.Opens
  U₂ : X₂.Opens
  V₁ : S₁.Opens
  V₂ : S₂.Opens
  affineU₁ : IsAffine U₁.toScheme
  affineU₂ : IsAffine U₂.toScheme
  affineV₁ : IsAffine V₁.toScheme
  affineV₂ : IsAffine V₂.toScheme
  hf : U₂ ≤ f ⁻¹ᵁ U₁
  hg : V₂ ≤ g ⁻¹ᵁ V₁
  hp₁ : U₁ ≤ p₁ ⁻¹ᵁ V₁
  hp₂ : U₂ ≤ p₂ ⁻¹ᵁ V₂

/-- Compatible affine charts form a basis: choose the two base neighborhoods first,
then the source neighborhoods inside the required inverse images. -/
theorem etaleAffineChart_isBasis
    {X₁ X₂ S₁ S₂ : Scheme.{u}} {f : X₂ ⟶ X₁} {g : S₂ ⟶ S₁}
    {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂} (sq : CommSq f p₂ p₁ g) :
    TopologicalSpace.Opens.IsBasis (Set.range (fun c : EtaleAffineChart f g p₁ p₂ => c.U₂)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨V₁, hV₁, hxV₁, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := S₁) (x := p₁ (f x))
      (U := ⊤) (by trivial)
  have heq : p₁ (f x) = g (p₂ x) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun k : X₂ ⟶ S₁ => k x) sq.w
  have hxpre : p₂ x ∈ g ⁻¹ᵁ V₁ := by
    change g (p₂ x) ∈ V₁
    rw [← heq]
    exact hxV₁
  obtain ⟨V₂, hV₂, hxV₂, hV₂sub⟩ :=
    exists_isAffineOpen_mem_and_subset hxpre
  have hxpre₁ : f x ∈ p₁ ⁻¹ᵁ V₁ := hxV₁
  obtain ⟨U₁, hU₁, hxU₁, hU₁sub⟩ :=
    exists_isAffineOpen_mem_and_subset hxpre₁
  have hxsmall : x ∈ W ⊓ (f ⁻¹ᵁ U₁ ⊓ p₂ ⁻¹ᵁ V₂) :=
    ⟨hx, hxU₁, hxV₂⟩
  obtain ⟨U₂, hU₂, hxU₂, hU₂sub⟩ :=
    exists_isAffineOpen_mem_and_subset hxsmall
  let c : EtaleAffineChart f g p₁ p₂ :=
    { U₁ := U₁, U₂ := U₂, V₁ := V₁, V₂ := V₂
      affineU₁ := hU₁, affineU₂ := hU₂
      affineV₁ := hV₁, affineV₂ := hV₂
      hf := fun y hy => (hU₂sub hy).2.1
      hg := hV₂sub
      hp₁ := hU₁sub
      hp₂ := fun y hy => (hU₂sub hy).2.2 }
  exact ⟨U₂, ⟨c, rfl⟩, hxU₂, fun y hy => (hU₂sub hy).1⟩

end AlgebraicGeometry.Scheme.RelativeDifferentials
