/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.Free.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.FixedRight
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.Algebra.Category.ModuleCat.SquareZeroExtension.Kernel
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Bounded
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CellModel
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.BoundedAbove
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical obstruction class of a bounded-above derived module

Along a square-zero surjection `f : R' →+* R` with kernel `I`, every `K` in `D⁻(R)` has a
canonical morphism `ω(K) : K ⟶ K ⊗[R]^L I[2]` in `D(R)`, obtained from a bounded-above
termwise-free replacement by lifting matrix coefficients of the differentials along `f` and
factoring `d' ∘ d'` through `I`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape
open DerivedCategory
open HomologicalComplex
open scoped DerivedTensorProduct
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace ModuleCat.SquareZeroExtension

variable {R' R : Type u} [CommRing R'] [CommRing R]

/-- The coefficientwise lift of an element of `R` along a square-zero surjection, sending `0` to
`0`. -/
private def liftCoeff (f : R' →+* R) [f.IsSquareZeroExtension] (r : R) : R' :=
  have := Classical.decEq R
  if r = 0 then 0
  else Function.surjInv (RingHom.IsSquareZeroExtension.surjective (f := f)) r

/-- `liftCoeff` preserves zero. -/
private theorem liftCoeff_zero (f : R' →+* R) [f.IsSquareZeroExtension] :
    liftCoeff f 0 = 0 := by
  classical
  simp [liftCoeff]

/-- Restrict a coefficient in `R'` to the kernel of a square-zero surjection, sending
non-kernel coefficients to `0`. -/
private def coeffToKer (f : R' →+* R) [f.IsSquareZeroExtension] (r : R') : RingHom.ker f :=
  have := Classical.decEq R
  if h : f r = 0 then ⟨r, h⟩ else 0

/-- `coeffToKer` preserves zero. -/
private theorem coeffToKer_zero (f : R' →+* R) [f.IsSquareZeroExtension] :
    coeffToKer f 0 = 0 := by
  classical
  apply Subtype.ext
  simp [coeffToKer]

/-- Lift an `R`-linear map of free modules along a square-zero surjection by lifting matrix
coefficients of the images of basis vectors. -/
private def liftFreeLinearMap (f : R' →+* R) [f.IsSquareZeroExtension] {ι κ : Type u}
    (φ : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ) :
    ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ :=
  ModuleCat.ofHom
    (Finsupp.lift (κ →₀ R') R' ι fun i ↦
      Finsupp.mapRange (liftCoeff f)
        (have := Classical.decEq R; dite_eq_left (rfl : (0 : R) = 0))
        (φ.hom (Finsupp.single i (1 : R))))

/-- A chosen integer witnessing that a derived object is cohomologically bounded above. -/
private def isBoundedAboveBound (K : DerivedCategory (ModuleCat.{u} R))
    (hK : K.IsBoundedAbove) : ℤ :=
  Classical.choose hK

/-- The chosen cohomological upper bound bounds the object. -/
private instance instIsLE_isBoundedAboveBound (K : DerivedCategory (ModuleCat.{u} R))
    (hK : K.IsBoundedAbove) :
    K.IsLE (isBoundedAboveBound K hK) :=
  Classical.choose_spec hK

/-- A cochain preimage inherits the derived object's cohomological upper bound. -/
private instance instObjPreimage_isLE (K : DerivedCategory (ModuleCat.{u} R)) {n : ℤ}
    [K.IsLE n] :
    (DerivedCategory.Q.objPreimage K).IsLE n :=
  (DerivedCategory.isLE_Q_obj_iff (DerivedCategory.Q.objPreimage K) n).mp
    (DerivedCategory.TStructure.t.isLE_of_iso
      (DerivedCategory.Q.objObjPreimageIso K).symm n)

/-- A bounded-above cochain representative of a derived object, obtained by truncating a
chosen preimage. -/
private def boundedRepresentative (K : DerivedCategory (ModuleCat.{u} R))
    (hK : K.IsBoundedAbove) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (DerivedCategory.Q.objPreimage K).truncLE (isBoundedAboveBound K hK)

/-- One degree of a bounded-above termwise-free replacement: free generators, the comparison
to the original complex, and the cochain differential as a map of free modules. -/
private abbrev FreeReplacementStage (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (k : ℕ) :=
  Σ ι : Type u, Σ κ : Type u,
    (ModuleCat.Free.obj.{u, u} R ι ⟶ K.X (a + 1 - k)) ×
      (ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)

/-- Degree identity used to compare `K.X a` with the `k = 1` stage target. -/
private theorem freeReplacement_stage1_deg (a : ℤ) : a = a + 1 - (1 : ℕ) := by omega

/-- Degree identity aligning the pullback target with the previous stage comparison. -/
private theorem freeReplacement_pullbackDeg (a : ℤ) (k : ℕ) :
    a + 1 - ((k + 1 : ℕ) : ℤ) = a - (k + 1 : ℕ) + 1 := by omega

/-- Degree identity aligning the new stage comparison with the pullback source. -/
private theorem freeReplacement_toKDeg (a : ℤ) (k : ℕ) :
    a - (k + 1 : ℕ) = a + 1 - ((k + 2 : ℕ) : ℤ) := by omega

/-- The `ℕ`-offset of cohomological degree `n` relative to the bound `a`. -/
private def freeReplacementOffset (a n : ℤ) : ℕ :=
  Int.toNat (a + 1 - n)

/-- The offset description of degree `n` recovers `n` after subtracting from `a + 1`,
provided `n ≤ a + 1`. -/
private theorem freeReplacement_degree_eq (a n : ℤ) (hn : n ≤ a + 1) :
    a + 1 - freeReplacementOffset a n = n := by
  simp only [freeReplacementOffset, Int.toNat_of_nonneg (by omega : 0 ≤ a + 1 - n)]
  omega

/-- Reverse the localized truncation comparison using its cohomological upper bound. -/
private def ιTruncLEDerivedInv (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove) :
    DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage K) ⟶
      DerivedCategory.Q.obj (boundedRepresentative K hK) :=
  (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    ((DerivedCategory.Q.objPreimage K).ιTruncLE (isBoundedAboveBound K hK))
    ((CochainComplex.quasiIso_ιTruncLE_iff _ _).mpr inferInstance)).inv

-- The public map uses private cochain machinery only in its implementation.

-- The public comparison uses the private degree-zero cochain presentation in its body.

variable {S' : Type u} [CommRing S']

end ModuleCat.SquareZeroExtension

