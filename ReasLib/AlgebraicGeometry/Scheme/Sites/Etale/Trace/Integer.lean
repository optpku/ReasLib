/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.LocallyConstant.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer

/-!
# Integer sections for weighted étale traces

These constructions evaluate a section of the constant integer sheaf on an étale
scheme by taking its germ at a geometric point. Evaluation at an ordinary point
uses the algebraic closure of its residue field. The level sets of a locally
constant integer-valued function give open étale subschemes carrying the
corresponding constant sections.

The fiber sum `supportedFiberSum` adds contributions only at points where the
section value is nonzero, assuming this support is finite in each fiber.
-/

-- Local declaration justification (metaprogramming implementation): Exposed constructors
-- require private proof laws to remain accessible under Lean module visibility checks.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale.FiniteSupport
open scoped BigOperators AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.WeightingTrace

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

/-- The coefficient object of the constant integer sheaf. -/
abbrev integerCoeff : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} ℤ)

/-- The sheafification unit of the constant integer presheaf at an étale object. -/
def constantIntegerToSheafify {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}] (U : S.Etale) :
    integerCoeff ⟶ (constantIntegerSheaf S.smallEtaleTopology).obj.obj (op U) :=
  (toSheafify S.smallEtaleTopology
      ((Functor.const S.Etaleᵒᵖ).obj integerCoeff)).app (op U)

/-- The canonical geometric point over a scheme point, with source field the
algebraic closure of the residue field. -/
def residueGeometricPoint {S : Scheme.{u}} (x : S) : GeometricPoint S :=
  GeometricPoint.of (AlgebraicClosure (S.residueField x))
    (Spec.map (CommRingCat.ofHom
        (algebraMap (S.residueField x)
          (AlgebraicClosure (S.residueField x)))) ≫
      S.fromSpecResidueField x)

/-- The comparison from the stalk of a constant integer presheaf to `integerCoeff`. -/
def constantPresheafFiberToCoeff (S : Scheme.{u})
    (Φ : GrothendieckTopology.Point.{u} S.smallEtaleTopology) :
    Φ.presheafFiber.obj ((Functor.const S.Etaleᵒᵖ).obj integerCoeff) ⟶
      integerCoeff :=
  Φ.presheafFiberDesc (fun _ _ ↦ 𝟙 integerCoeff)

/-- The geometric point of `S` obtained by composing a geometric point of an
étale `S`-scheme with its structure morphism. -/
def etaleGeometricPoint {S : Scheme.{u}} (U : S.Etale)
    (ū : GeometricPoint U.left) : GeometricPoint S where
  toFieldValuedPoint := FieldValuedPoint.of ū.K (ū.hom ≫ U.hom)
  isAlgClosed := ū.isAlgClosed

/-- Evaluating a section of `underline ℤ` at a geometric point of `U`, via the
geometric germ and the stalk comparison of sheafification. -/
def integerGermValue {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    (U : S.Etale) (σ : (constantIntegerSheaf S.smallEtaleTopology).obj.obj (op U))
    (ū : GeometricPoint U.left) : ℤ :=
  (((constantPresheafFiberToCoeff S
        (toSmallEtalePoint (etaleGeometricPoint U ū))).hom
      ((((toSmallEtalePoint (etaleGeometricPoint U ū)).presheafToSheafCompSheafFiberIso
            AddCommGrpCat.{u}).hom.app
          ((Functor.const S.Etaleᵒᵖ).obj integerCoeff)).hom
        (((toSmallEtalePoint (etaleGeometricPoint U ū)).toPresheafFiber U
            (Over.homMk ū.hom) (constantIntegerSheaf S.smallEtaleTopology).obj).hom σ)))).down

/-- Evaluating a section of `underline ℤ` at a point, via the residue-field
geometric point. -/
def integerSectionValue {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    (U : S.Etale) (σ : (constantIntegerSheaf S.smallEtaleTopology).obj.obj (op U))
    (x : U.left) : ℤ :=
  integerGermValue U σ (residueGeometricPoint x)

/-- The clopen level set of a locally constant integer-valued function on an
étale `Y`-scheme. -/
def locallyConstantLevelOpen (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) (n : ℤ) : V.left.Opens :=
  ⟨{v | φ v = n}, hφ.isOpen_fiber n⟩

/-- The étale `Y`-scheme associated to a level set of a locally constant
function on `V`. -/
def locallyConstantLevelEtale (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) (n : ℤ) : Y.Etale :=
  mk ((locallyConstantLevelOpen V φ hφ n).ι ≫ V.hom)

/-- Constant integer sections on the level sets of `φ`, as a compatible family
out of `integerCoeff`. -/
def locallyConstantLevelFamily (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) (n : ℤ) :
    integerCoeff ⟶
      (constantIntegerSheaf Y.smallEtaleTopology).obj.obj
        (op (locallyConstantLevelEtale V φ hφ n)) :=
  (n • 𝟙 integerCoeff) ≫
    constantIntegerToSheafify (locallyConstantLevelEtale V φ hφ n)

/-- Sum a contribution over a section's finite nonzero fibre support. Neither
the ambient fibres nor the global range of the section need be finite. -/
def supportedFiberSum {ι κ : Type u} (p : ι → κ) (s a : ι → ℤ)
    (hf : ∀ y, {i | p i = y ∧ s i ≠ 0}.Finite) (y : κ) : ℤ :=
  (hf y).toFinset.sum a

end AlgebraicGeometry.Scheme.Etale.WeightingTrace

end
