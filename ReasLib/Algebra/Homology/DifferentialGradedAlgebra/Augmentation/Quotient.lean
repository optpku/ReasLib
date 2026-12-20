/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Quotient
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Predifferential
public import ReasLib.LinearAlgebra.QuotientByIdeal.Scalar
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped

/-!
# Quotients of augmented chain differential graded algebras

This leaf lifts the degreewise quotient of a chain-graded algebra to chain DGAs and their
homomorphisms.  For an augmentation `A ⟶ S`, it also constructs the canonical augmentation
after quotienting the base by `I`, with target `S ⧸ I.map (algebraMap R S)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape HomologicalComplex

universe u v

namespace HomologicalComplex

variable {R : Type u} [CommRing R]

/-- The canonical map from degree-zero elements to their homology classes when the outgoing
differential vanishes.  The lift uses the existing cycles object. -/
noncomputable def degreeZeroClassMap (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (hd : K.d 0 (-1) = 0) : K.X 0 →ₗ[R] K.homology 0 :=
  (K.liftCycles (𝟙 _) (-1) (by apply (ComplexShape.down ℤ).next_eq'; decide)
    (by simp [hd]) ≫ K.homologyπ 0).hom

/-- On a bundled cycle, the degree-zero class map is the canonical homology projection. -/
theorem degreeZeroClassMap_iCycles (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (hd : K.d 0 (-1) = 0) (x : K.cycles 0) :
    degreeZeroClassMap K hd (K.iCycles 0 x) = K.homologyπ 0 x := by
  have h : K.iCycles 0 ≫ K.liftCycles (𝟙 _) (-1)
      (by apply (ComplexShape.down ℤ).next_eq'; decide) (by simp [hd]) = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles 0)]
    simp
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f ≫ K.homologyπ 0) h) x

/-- Every degree-zero homology class has a degree-zero representative. -/
theorem degreeZeroClassMap_surjective (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (hd : K.d 0 (-1) = 0) : Function.Surjective (degreeZeroClassMap K hd) := by
  intro x
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance x
  exact ⟨K.iCycles 0 x, degreeZeroClassMap_iCycles K hd x⟩

/-- A degree-zero cycle represents zero precisely when it is an incoming boundary. -/
theorem homologyπ_zero_iff_boundary (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (x : K.cycles 0) :
    K.homologyπ 0 x = 0 ↔ ∃ y : K.X 1, K.d 1 0 y = K.iCycles 0 x := by
  let S : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (K.toCycles 1 0) (K.homologyπ 0) (K.toCycles_comp_homologyπ 1 0)
  have hS : S.Exact := S.exact_of_g_is_cokernel
    (K.homologyIsCokernel 1 0 (by apply (ComplexShape.down ℤ).prev_eq'; decide))
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := S.moduleCat_exact_iff.mp hS x hx
    refine ⟨y, ?_⟩
    have h := congrArg (fun z ↦ K.iCycles 0 z) hy
    exact (ConcreteCategory.congr_hom (K.toCycles_i 1 0) y).symm.trans h
  · rintro ⟨y, hy⟩
    have hi : K.toCycles 1 0 y = x := by
      apply (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance
      exact (ConcreteCategory.congr_hom (K.toCycles_i 1 0) y).trans hy
    rw [← hi]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 1 0) y

/-- The degree-zero class of an element vanishes precisely when it is a boundary. -/
theorem degreeZeroClassMap_zero_iff (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (hd : K.d 0 (-1) = 0) (x : K.X 0) :
    K.degreeZeroClassMap hd x = 0 ↔ ∃ y : K.X 1, K.d 1 0 y = x := by
  change K.homologyπ 0
    (K.liftCycles (𝟙 _) (-1) (by apply (ComplexShape.down ℤ).next_eq'; decide)
      (by simp [hd]) x) = 0 ↔ _
  rw [homologyπ_zero_iff_boundary]
  have hi := ConcreteCategory.congr_hom
    (K.liftCycles_i (𝟙 _) (-1)
      (by apply (ComplexShape.down ℤ).next_eq'; decide) (by simp [hd])) x
  change K.iCycles 0 _ = x at hi
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy.trans hi⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hy.trans hi.symm⟩

/-- Every incoming differential has zero degree-zero class. -/
theorem degreeZeroClassMap_boundary (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (hd : K.d 0 (-1) = 0) (y : K.X 1) :
    K.degreeZeroClassMap hd (K.d 1 0 y) = 0 :=
  (K.degreeZeroClassMap_zero_iff hd _).mpr ⟨y, rfl⟩

/-- The class map identifies exactly the representatives differing by a boundary. -/
theorem degreeZeroClassMap_eq_iff (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (hd : K.d 0 (-1) = 0) (x y : K.X 0) :
    K.degreeZeroClassMap hd x = K.degreeZeroClassMap hd y ↔
      ∃ z : K.X 1, K.d 1 0 z = x - y := by
  rw [← sub_eq_zero, ← map_sub, degreeZeroClassMap_zero_iff]

/-- The class map commutes with the canonical homology map of a chain map. -/
theorem degreeZeroClassMap_naturality
    {K L : ChainComplex (ModuleCat.{v} R) ℤ}
    (hK : K.d 0 (-1) = 0) (hL : L.d 0 (-1) = 0) (f : K ⟶ L) (x : K.X 0) :
    homologyMap f 0 (K.degreeZeroClassMap hK x) =
      L.degreeZeroClassMap hL (f.f 0 x) := by
  let a : K.X 0 ⟶ K.cycles 0 := K.liftCycles (𝟙 _) (-1)
    (by apply (ComplexShape.down ℤ).next_eq'; decide) (by simp [hK])
  let b : L.X 0 ⟶ L.cycles 0 := L.liftCycles (𝟙 _) (-1)
    (by apply (ComplexShape.down ℤ).next_eq'; decide) (by simp [hL])
  have hab : a ≫ cyclesMap f 0 = f.f 0 ≫ b := by
    rw [← cancel_mono (L.iCycles 0)]
    simp [a, b, Category.assoc]
  change homologyMap f 0 (K.homologyπ 0 (a x)) = L.homologyπ 0 (b (f.f 0 x))
  exact (ConcreteCategory.congr_hom (homologyπ_naturality f 0) (a x)).trans
    (congrArg (L.homologyπ 0) (ConcreteCategory.congr_hom hab x))

end HomologicalComplex

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

namespace IdealQuotient

/-- The degree-`n` component of a chain DGA after quotienting by a base ideal. -/
abbrev Piece (A : ChainDGAlgebra.{u, v} R) (I : Ideal R) (n : ℤ) : Type v :=
  ChainGradedAlgebra.IdealQuotient.Piece A.toChainGradedAlgebra I n

end IdealQuotient

namespace IdealQuotient

end IdealQuotient

namespace Hom

variable {A B C : ChainDGAlgebra.{u, v} R}

end Hom

namespace IdealQuotient

variable {A : ChainDGAlgebra.{u, v} R}
variable {S : Type v} [CommRing S] [Algebra R S]

/-- The degree-zero representative map of an augmentation, followed by the quotient map onto
`S ⧸ I.map (algebraMap R S)`. -/
def augmentationRepresentativeMap (augmentation : Augmentation A S) (I : Ideal R) :
    A.X 0 →ₗ[R] S ⧸ I.map (algebraMap R S) :=
  (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).toLinearMap.comp
    (augmentation.toChainMap.f 0 ≫ (degreeZeroIso R S).hom).hom

/-- Multiples of the base ideal lie in the kernel of the representative augmentation map. -/
theorem smulTop_le_ker_augmentationRepresentativeMap
    (augmentation : Augmentation A S) (I : Ideal R) :
    I • (⊤ : Submodule R (A.X 0)) ≤
      LinearMap.ker (augmentationRepresentativeMap augmentation I) := by
  apply Submodule.smul_le.mpr
  intro r hr x _
  change augmentationRepresentativeMap augmentation I (r • x) = 0
  rw [(augmentationRepresentativeMap augmentation I).map_smul]
  have hr0 : algebraMap R (S ⧸ I.map (algebraMap R S)) r = 0 := by
    change Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  rw [Algebra.smul_def, hr0, zero_mul]

/-- The `R`-linear descent of the representative augmentation map to the quotient piece. -/
def augmentationLift (augmentation : Augmentation A S) (I : Ideal R) :
    Piece A I 0 →ₗ[R] S ⧸ I.map (algebraMap R S) :=
  (I • (⊤ : Submodule R (A.X 0))).liftQ
    (augmentationRepresentativeMap augmentation I)
    (smulTop_le_ker_augmentationRepresentativeMap augmentation I)

/-- The original quotient descent agrees with the canonical quotient of the degree-zero
linear map followed by the mapped-ideal comparison. -/
theorem augmentationLift_eq_quotientMap (augmentation : Augmentation A S) (I : Ideal R) :
    augmentationLift augmentation I =
      (Ideal.Quotient.Map.idealQuotientEquiv (R := R) (S := S) I).toLinearMap.comp
        ((augmentation.toChainMap.f 0 ≫ (degreeZeroIso R S).hom).hom.quotientMapByIdeal I) := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro x
  exact (Ideal.Quotient.Map.idealQuotientEquiv_apply_mk I
    ((degreeZeroIso R S).hom (augmentation.toChainMap.f 0 x))).symm

/-- The descended augmentation map respects the canonical quotient-ring scalar action. -/
theorem augmentationLift_map_smul (augmentation : Augmentation A S) (I : Ideal R)
    (r : R ⧸ I) (x : Piece A I 0) :
    augmentationLift augmentation I (r • x) =
      r • augmentationLift augmentation I x :=
  (augmentationLift augmentation I).map_smul_of_quotient r x

/-- The quotient-linear degree-zero map associated to an augmentation. -/
def augmentationDegreeZeroMap (augmentation : Augmentation A S) (I : Ideal R) :
    Piece A I 0 →ₗ[R ⧸ I] S ⧸ I.map (algebraMap R S) where
  toFun := augmentationLift augmentation I
  map_add' := (augmentationLift augmentation I).map_add
  map_smul' := augmentationLift_map_smul augmentation I

end IdealQuotient

namespace Augmentation

variable {A : ChainDGAlgebra.{u, v} R}
variable {S : Type v} [CommRing S] [Algebra R S]

variable [A.IsStrictlyCommutative]

end Augmentation

end ChainDGAlgebra

/- The scalar tower for each quotient homogeneous component is supplied by the neutral quotient
module owner, rather than by a DGA-specific instance. -/
