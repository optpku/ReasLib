/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.Algebra.Category.ModuleCat.FiniteFree.RankOne
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.GradedPieces
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.BasicOpen
public import ReasLib.Topology.Sheaf.GlobalSections.ConstantInteger
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject.AddCommGrp
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Logarithmic Hodge generators on standard projective space

This file records the diagonal Hodge cohomology modules of standard projective space and the
Čech sections given by wedges of logarithmic differentials of consecutive coordinate-ratio
transition units.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The support of the logarithmic Hodge cocycle: the whole space in degree zero, and the
intersection of the selected coordinate charts otherwise. -/
noncomputable def hodgeChernSupport (A : Type u) [CommRing A] (n p : ℕ)
    (I : Fin (p + 1) → Fin (n + 1)) : (scheme A n).Opens :=
  if p = 0 then ⊤
  else ⨅ k : Fin (p + 1), (coordinateBasicOpen (R := A) n (I k) : (scheme A n).Opens)

/-- The coordinate polynomial `T_i` is homogeneous of degree one. -/
theorem coordinate_isHomogeneous_one (A : Type u) [CommRing A] (n : ℕ)
    (i : Fin (n + 1)) :
    coordinate (R := A) n i ∈ grading A n 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 (coordinate (R := A) n i)).2
    (MvPolynomial.isHomogeneous_X A i)

/-- The homogeneous localization away from the product of two coordinate polynomials. -/
abbrev coordinatePairAway (A : Type u) [CommRing A] (n : ℕ) (i j : Fin (n + 1)) :=
  HomogeneousLocalization.Away (grading A n)
    (coordinate (R := A) n i * coordinate (R := A) n j)

/-- The product `T_i T_j` is homogeneous of degree two. -/
theorem coordinate_mul_mem_grading_two (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) :
    coordinate (R := A) n i * coordinate (R := A) n j ∈ grading A n 2 :=
  SetLike.mul_mem_graded
    (coordinate_isHomogeneous_one A n i)
    (coordinate_isHomogeneous_one A n j)

/-- The basic open of a product of two coordinates is the intersection of the two charts. -/
theorem coordinatePairBasicOpen_eq (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) :
    basicOpen (R := A) n (coordinate (R := A) n i * coordinate (R := A) n j) =
      (coordinateBasicOpen (R := A) n i : (scheme A n).Opens) ⊓
        (coordinateBasicOpen (R := A) n j : (scheme A n).Opens) :=
  Proj.basicOpen_mul (grading A n)
    (coordinate (R := A) n i) (coordinate (R := A) n j)

/-- A multi-chart intersection is contained in each consecutive coordinate-pair overlap. -/
theorem hodgeChernSupport_le_coordinatePair (A : Type u) [CommRing A]
    (n p : ℕ) (hp : p ≠ 0) (I : Fin (p + 1) → Fin (n + 1)) (k : Fin p) :
    hodgeChernSupport A n p I ≤
      basicOpen (R := A) n
        (coordinate (R := A) n (I k.castSucc) * coordinate (R := A) n (I k.succ)) := by
  have hsup :
      hodgeChernSupport A n p I =
        ⨅ t : Fin (p + 1),
          (coordinateBasicOpen (R := A) n (I t) : (scheme A n).Opens) :=
    if_neg hp
  rw [hsup, coordinatePairBasicOpen_eq]
  exact le_inf (iInf_le _ k.castSucc) (iInf_le _ k.succ)

/-- The degree-zero fraction `T_j / T_i` in the homogeneous localization away from `T_i T_j`. -/
noncomputable def coordinatePairRatio (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) : coordinatePairAway A n i j :=
  HomogeneousLocalization.Away.isLocalizationElem
    (coordinate_mul_mem_grading_two A n i j)
    (coordinate_isHomogeneous_one A n j)

/-- The inverse ratio `T_i / T_j` on `D₊(T_i T_j)`. -/
noncomputable def coordinatePairRatioInv (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) : coordinatePairAway A n i j :=
  HomogeneousLocalization.Away.isLocalizationElem
    (coordinate_mul_mem_grading_two A n i j)
    (coordinate_isHomogeneous_one A n i)

/-- Consecutive coordinate ratios are inverse units on the pair overlap. -/
theorem coordinatePairRatio_mul_inv (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) :
    coordinatePairRatio A n i j * coordinatePairRatioInv A n i j = 1 := by
  ext
  simp [coordinatePairRatio, coordinatePairRatioInv,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one]
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp
  ring

/-- Consecutive coordinate inverse ratios multiply to one in the opposite order. -/
theorem coordinatePairRatioInv_mul (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) :
    coordinatePairRatioInv A n i j * coordinatePairRatio A n i j = 1 := by
  ext
  simp [coordinatePairRatio, coordinatePairRatioInv,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one]
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp
  ring

/-- The ratio `T_j / T_i` as a unit on `D₊(T_i T_j)`. -/
noncomputable def coordinatePairRatioUnit (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) : (coordinatePairAway A n i j)ˣ where
  val := coordinatePairRatio A n i j
  inv := coordinatePairRatioInv A n i j
  val_inv := coordinatePairRatio_mul_inv A n i j
  inv_val := coordinatePairRatioInv_mul A n i j

/-- Canonical identification of the pair-overlap localization with sections on
`D₊(T_i) ∩ D₊(T_j)`. -/
noncomputable def coordinatePairSectionsIso (A : Type u) [CommRing A] (n : ℕ)
    (i j : Fin (n + 1)) :
    CommRingCat.of (coordinatePairAway A n i j) ≅
      Γ(scheme A n, basicOpen (R := A) n
        (coordinate (R := A) n i * coordinate (R := A) n j)) :=
  Proj.basicOpenIsoAway (grading A n)
    (coordinate (R := A) n i * coordinate (R := A) n j)
    (coordinate_mul_mem_grading_two A n i j) (by decide : 0 < 2)

/-- The unit `T_{I(k+1)} / T_{I k}` on the multi-chart intersection, obtained by restricting
the pair-overlap ratio. -/
noncomputable def hodgeChernTransitionUnit (A : Type u) [CommRing A]
    (n p : ℕ) (hp : p ≠ 0) (I : Fin (p + 1) → Fin (n + 1)) (k : Fin p) :
    ((scheme A n).sheaf.1.obj (op (hodgeChernSupport A n p I)))ˣ :=
  Units.map
    (((scheme A n).presheaf.map
        (homOfLE (hodgeChernSupport_le_coordinatePair A n p hp I k)).op).hom.toMonoidHom)
    (Units.map (coordinatePairSectionsIso A n (I k.castSucc) (I k.succ)).hom.hom.toMonoidHom
      (coordinatePairRatioUnit A n (I k.castSucc) (I k.succ)))

end AlgebraicGeometry.ProjectiveSpace
