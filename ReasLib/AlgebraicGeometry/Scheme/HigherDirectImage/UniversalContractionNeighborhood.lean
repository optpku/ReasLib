/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.ContractionNeighborhood
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver

/-!
# Universal contraction neighborhoods

For a morphism `f : X ⟶ Y` and a point `s` of the base `S`,
`UniversalContractionNeighborhood` packages an open `U ⊆ Y` containing
the fiber over `s`. It records flatness of `U` and its inverse image over
`S`, the fiber dimension bound of one for the restricted morphism,
vanishing of the degree-one higher direct image of the structure sheaf,
and the structure sheaf isomorphism. The same conditions are required
after arbitrary base change over `S`.

`UniversalContractionNeighborhood.ofContractionNeighborhood` uses the
fiber dimension and vanishing data of a contraction neighborhood and adds
the required flatness and structure sheaf isomorphism data.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.HigherDirectImage

/-- An open neighbourhood on which flatness, the fibre-dimension bound,
degree-one vanishing, and the structure-sheaf isomorphism hold, universally
after base change over the base scheme. -/
structure UniversalContractionNeighborhood.{u} {X Y S : Scheme.{u}}
    (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (s : S) where
  /-- The chosen open neighbourhood in `Y`. -/
  openSet : Y.Opens
  /-- Every point of the fibre `Yₛ` belongs to the chosen open. -/
  containsFiber : ∀ yₛ : q.fiber s, q.fiberι s yₛ ∈ openSet
  /-- The chosen open is flat over `S`. -/
  flatTargetOverBase : Flat (openSet.ι ≫ q)
  /-- The inverse image of the chosen open is flat over `S`. -/
  flatSourceOverBase : Flat ((f ⁻¹ᵁ openSet).ι ≫ p)
  /-- The fibres of the restricted morphism have dimension at most one. -/
  fiberDimensionLEOne : ∀ y : openSet,
    topologicalKrullDim ((f ∣_ openSet).fiber y) ≤ (1 : WithBot ℕ∞)
  /-- The restriction of `R¹ f_* 𝒪_X` to the chosen open vanishes. -/
  degreeOneIsZero : IsZero
    ((RingedSpace.Hom.higherDirectImageModule f.toShHom
      (SheafOfModules.unit X.ringCatSheaf) 1).over openSet)
  /-- The structure-sheaf map for the restricted morphism is an isomorphism. -/
  structureSheafMapIsIso : IsIso
    (RingedSpace.Hom.commRingSheafPushforwardMap (f ∣_ openSet).toShHom)
  /-- Every base change of the chosen open along a morphism `S' ⟶ S` is flat over `S'`. -/
  baseChangeFlatTargetOverBase :
    ∀ {Y' S' : Scheme.{u}} (g : S' ⟶ S)
      (gY : Y' ⟶ openSet) (q' : Y' ⟶ S'),
      IsPullback gY q' (openSet.ι ≫ q) g → Flat q'
  /-- The base-changed inverse image is flat over the new base scheme. -/
  baseChangeFlatSourceOverBase :
    ∀ {X' Y' S' : Scheme.{u}} (g : S' ⟶ S)
      (gY : Y' ⟶ openSet) (q' : Y' ⟶ S'),
      IsPullback gY q' (openSet.ι ≫ q) g →
        ∀ (gX : X' ⟶ (f ⁻¹ᵁ openSet).toScheme) (f' : X' ⟶ Y'),
          IsPullback gX f' (f ∣_ openSet) gY → Flat (f' ≫ q')
  /-- The fibre-dimension bound persists after every base change over `S`. -/
  baseChangeFiberDimensionLEOne :
    ∀ {X' Y' S' : Scheme.{u}} (g : S' ⟶ S)
      (gY : Y' ⟶ openSet) (q' : Y' ⟶ S'),
      IsPullback gY q' (openSet.ι ≫ q) g →
        ∀ (gX : X' ⟶ (f ⁻¹ᵁ openSet).toScheme) (f' : X' ⟶ Y'),
          IsPullback gX f' (f ∣_ openSet) gY →
            ∀ y' : Y', topologicalKrullDim (f'.fiber y') ≤ (1 : WithBot ℕ∞)
  /-- Degree-one higher-direct-image vanishing persists after every base change over `S`. -/
  baseChangeDegreeOneIsZero :
    ∀ {X' Y' S' : Scheme.{u}} (g : S' ⟶ S)
      (gY : Y' ⟶ openSet) (q' : Y' ⟶ S'),
      IsPullback gY q' (openSet.ι ≫ q) g →
        ∀ (gX : X' ⟶ (f ⁻¹ᵁ openSet).toScheme) (f' : X' ⟶ Y'),
          IsPullback gX f' (f ∣_ openSet) gY →
            IsZero (RingedSpace.Hom.higherDirectImageModule f'.toShHom
              (SheafOfModules.unit X'.ringCatSheaf) 1)
  /-- The structure-sheaf map remains an isomorphism after every base change over `S`. -/
  baseChangeStructureSheafMapIsIso :
    ∀ {X' Y' S' : Scheme.{u}} (g : S' ⟶ S)
      (gY : Y' ⟶ openSet) (q' : Y' ⟶ S'),
      IsPullback gY q' (openSet.ι ≫ q) g →
        ∀ (gX : X' ⟶ (f ⁻¹ᵁ openSet).toScheme) (f' : X' ⟶ Y'),
          IsPullback gX f' (f ∣_ openSet) gY → IsIso
            (RingedSpace.Hom.commRingSheafPushforwardMap f'.toShHom)

universe u

variable {X Y S : Scheme.{u}}

namespace UniversalContractionNeighborhood

/-- Upgrade a contraction neighbourhood once target flatness and the direct and
base-changed structure-sheaf isomorphisms and flatness facts are available. -/
def ofContractionNeighborhood (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (s : S)
    (N : ContractionNeighborhood p q f s)
    (flatTargetOverBase : Flat (N.openSet.ι ≫ q))
    (structureSheafMapIsIso : IsIso
      (RingedSpace.Hom.commRingSheafPushforwardMap (f ∣_ N.openSet).toShHom))
    (baseChangeFlatTargetOverBase :
      ∀ {Y' S' : Scheme.{u}} (g : S' ⟶ S)
        (gY : Y' ⟶ N.openSet) (q' : Y' ⟶ S'),
        IsPullback gY q' (N.openSet.ι ≫ q) g → Flat q')
    (baseChangeFlatSourceOverBase :
      ∀ {X' Y' S' : Scheme.{u}} (g : S' ⟶ S)
        (gY : Y' ⟶ N.openSet) (q' : Y' ⟶ S'),
        IsPullback gY q' (N.openSet.ι ≫ q) g →
          ∀ (gX : X' ⟶ (f ⁻¹ᵁ N.openSet).toScheme) (f' : X' ⟶ Y'),
            IsPullback gX f' (f ∣_ N.openSet) gY → Flat (f' ≫ q'))
    (baseChangeStructureSheafMapIsIso :
      ∀ {X' Y' S' : Scheme.{u}} (g : S' ⟶ S)
        (gY : Y' ⟶ N.openSet) (q' : Y' ⟶ S'),
        IsPullback gY q' (N.openSet.ι ≫ q) g →
          ∀ (gX : X' ⟶ (f ⁻¹ᵁ N.openSet).toScheme) (f' : X' ⟶ Y'),
            IsPullback gX f' (f ∣_ N.openSet) gY → IsIso
              (RingedSpace.Hom.commRingSheafPushforwardMap f'.toShHom)) :
    UniversalContractionNeighborhood p q f s where
  openSet := N.openSet
  containsFiber := N.containsFiber
  flatTargetOverBase := flatTargetOverBase
  flatSourceOverBase := N.flatOverBase
  fiberDimensionLEOne := N.fiberDimensionLEOne
  degreeOneIsZero := N.degreeOneIsZero
  structureSheafMapIsIso := structureSheafMapIsIso
  baseChangeFlatTargetOverBase := baseChangeFlatTargetOverBase
  baseChangeFlatSourceOverBase := baseChangeFlatSourceOverBase
  baseChangeFiberDimensionLEOne := fun _ _ _ _ gX f' hf ↦
    N.baseChangeFiberDimensionLEOne gX f' _ hf
  baseChangeDegreeOneIsZero := fun _ _ _ _ gX f' hf ↦
    N.baseChangeDegreeOneIsZero gX f' _ hf
  baseChangeStructureSheafMapIsIso := baseChangeStructureSheafMapIsIso

end UniversalContractionNeighborhood

end AlgebraicGeometry.Scheme.HigherDirectImage
