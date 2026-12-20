/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/GradedObject/GradedVectorSpace.lean
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import ReasLib.CategoryTheory.GradedObject.KoszulBraiding
public import ReasLib.CategoryTheory.GradedObject.Monoidal.Dual
public import ReasLib.CategoryTheory.Monoidal.Duality.Module

/-! # Duality of graded vector spaces -/

@[expose] public section

universe u

namespace CategoryTheory.GradedObject

open CategoryTheory Limits MonoidalCategory
open GradedObject.Monoidal

variable {F : Type u} [Field F]

/-- A graded vector space has finite total dimension when every graded piece is finite
dimensional and its finite-rank support is finite. -/
def FiniteTotalDimension {I : Type*} (V : GradedObject I (ModuleCat F)) : Prop :=
  Set.Finite (_root_.GradedObject.finrankSupport V) ∧ ∀ i, FiniteDimensional F (V i)

/-- For graded vector spaces, finite total dimension can equivalently be expressed using the set
of nonzero graded pieces. -/
theorem finiteTotalDimension_iff {I : Type*} (V : GradedObject I (ModuleCat F)) :
    FiniteTotalDimension V ↔
      Set.Finite {i : I | ¬ IsZero (V i)} ∧ ∀ i, FiniteDimensional F (V i) := by
  have hsupp (h : ∀ i, FiniteDimensional F (V i)) :
      _root_.GradedObject.finrankSupport V = {i : I | ¬ IsZero (V i)} := by
    ext i
    let _ := h i
    simp [_root_.GradedObject.finrankSupport, Module.finrank_eq_zero_iff_of_free,
      ModuleCat.isZero_iff_subsingleton]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hsupp h ▸ hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨(hsupp h).symm ▸ hs, h⟩

namespace ExactPairing

variable {V W : GradedObject ℤ (ModuleCat F)}

/-- The degreewise evaluation written in the textbook order `W (-n) ⊗ V n`, using the
Koszul-signed swap. -/
noncomputable def koszulEvaluationHom (p : CategoryTheory.ExactPairing W V) (n : ℤ) :
    W (-n) ⊗ V n ⟶ 𝟙_ (ModuleCat F) :=
  ιTensorObj W V (-n) n 0 (neg_add_cancel n) ≫
    koszulBraidingHom W V 0 ≫ p.evaluation' 0 ≫ tensorUnit₀.hom

/-- The curried degreewise evaluation in the order `W (-n) → V n → F`. -/
noncomputable def koszulEvaluation (p : CategoryTheory.ExactPairing W V) (n : ℤ) :
    W (-n) →ₗ[F] V n →ₗ[F] F :=
  TensorProduct.curry (koszulEvaluationHom p n).hom

end ExactPairing

end CategoryTheory.GradedObject

namespace CategoryTheory.GradedObject.Monoidal

open CategoryTheory Category Limits MonoidalCategory ModuleCat
open scoped TensorProduct

universe uF

variable {I : Type} [AddGroup I] [DecidableEq I]

/-- Index type of the degree-`n` part of a tensor product. -/
abbrev TensorIndex (n : I) : Type := ((fun x : I × I => x.1 + x.2) ⁻¹' {n})

variable {F : Type uF} [Field F] (V W : GradedObject I (ModuleCat.{uF} F))

/-- **Stacks 0FFX**, the tag's degreewise formula: `(V ⊗ W)ⁿ` is the direct sum of `Vᵖ ⊗_F W^q`
over the pairs with `p + q = n`. The identification is the coproduct one, hence compatible with the
`ιTensorObj` inclusions — which a bare existence statement would forget. -/
@[stacks 0FFX "the degreewise formula for graded `F`-vector spaces, via the coproduct inclusions"]
noncomputable def tensorDegreeIso (n : I) :
    (V ⊗ W) n ≅ ModuleCat.of F
      (DirectSum (TensorIndex n) (fun a : TensorIndex n => V a.1.1 ⊗[F] W a.1.2)) :=
  ModuleCat.coprodIsoDirectSum (fun a : TensorIndex n => V a.1.1 ⊗ W a.1.2)

/-- The components of an element of `(V ⊗ W) n`. -/
noncomputable def tensorComponents (n : I) (x : (V ⊗ W) n) :
    DirectSum (TensorIndex n) (fun a : TensorIndex n => V a.1.1 ⊗[F] W a.1.2) :=
  (tensorDegreeIso V W n).hom.hom x

open scoped Classical in
lemma sum_ι_tensorComponents (n : I) (x : (V ⊗ W) n) :
    ∑ a ∈ (tensorComponents V W n x).support,
        (ιTensorObj V W a.1.1 a.1.2 n a.2).hom (tensorComponents V W n x a) = x := by
  have hx : (tensorDegreeIso V W n).inv.hom (tensorComponents V W n x) = x :=
    (tensorDegreeIso V W n).hom_inv_id_apply x
  conv_rhs => rw [← hx, ← DirectSum.sum_support_of (tensorComponents V W n x), map_sum]
  exact Finset.sum_congr rfl fun a _ => (ModuleCat.lof_coprodIsoDirectSum_inv_apply _ a _).symm

variable [ExactPairing V W]

/-- The coevaluation as an element of the degree-0 part. -/
noncomputable def coevaluationElement : (V ⊗ W) 0 :=
  ((η_ V W) 0).hom ((tensorUnit₀ (I := I) (C := ModuleCat.{uF} F)).inv.hom 1)

open scoped Classical in
/-- If the `(n, -n)` component of the coevaluation vanishes then so does `coevApply`. -/
lemma coevApply_eq_zero_of_notMem (n : I)
    (h : (⟨(n, -n), by simp⟩ : TensorIndex (0 : I)) ∉
      (tensorComponents V W 0 (coevaluationElement V W)).support) :
    coevApply V W n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (πTensorObj V W n (-n) 0 (add_neg_cancel n)).hom (coevaluationElement V W) = 0
  rw [← sum_ι_tensorComponents V W 0 (coevaluationElement V W), map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hane : ¬ (a.1.1 = n ∧ a.1.2 = -n) := fun ⟨h1, h2⟩ =>
    h ((Subtype.ext (Prod.ext h1 h2) : a = ⟨(n, -n), by simp⟩) ▸ ha)
  simpa using ConcreteCategory.congr_hom (ιTensorObj_πTensorObj_ne V W n (-n) a.1.1 a.1.2 0 a.2
    (add_neg_cancel n) hane) (tensorComponents V W 0 (coevaluationElement V W) a)

open scoped Classical in
theorem finite_support_coevApply : {n : I | coevApply V W n ≠ 0}.Finite :=
  ((tensorComponents V W 0 (coevaluationElement V W)).support.image
    fun a : TensorIndex (0 : I) => a.1.1).finite_toSet.subset
    fun n hn => not_not.1 fun hcon => hn (coevApply_eq_zero_of_notMem V W n fun hm =>
      hcon (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hm, rfl⟩)))

/-- Outside the finite support, the degree vanishes. -/
theorem isZero_of_coevApply_eq_zero (n : I) (h : coevApply V W n = 0) : Limits.IsZero (V n) := by
  let _ := exactPairingApply V W n
  exact CategoryTheory.ExactPairing.isZero_of_coevaluation_eq_zero (X := V n) (Y := W (-n)) h

theorem support_finite (V W : GradedObject I (ModuleCat.{uF} F)) [ExactPairing V W] :
    {n : I | ¬ Limits.IsZero (V n)}.Finite :=
  (finite_support_coevApply V W).subset fun n hn hc => hn (isZero_of_coevApply_eq_zero V W n hc)

/-- **Stacks 0FFV**, the finite-dimensionality clause on its own. -/
@[stacks 0FFV "the finite-dimensionality clause"]
theorem finiteDimensional_apply (V W : GradedObject I (ModuleCat.{uF} F)) [ExactPairing V W]
    (n : I) : FiniteDimensional F (V n) := by
  let _ := exactPairingApply V W n
  exact finite_of_exactPairing (V n) (W (-n))

/-- A dualizable graded vector space has finite total dimension and the induced evaluation
in each degree is a perfect pairing. -/
@[stacks 0FFV]
theorem finiteTotalDimension_and_isPerfPair_of_exactPairing :
    FiniteTotalDimension V ∧ ∀ n, (exactPairingApply V W n).evaluationLinear.IsPerfPair := by
  refine ⟨(finiteTotalDimension_iff V).mpr ⟨support_finite V W, finiteDimensional_apply V W⟩, ?_⟩
  intro n
  let _ := exactPairingApply V W n
  exact ModuleCat.isPerfPair_evaluationLinear (V n) (W (-n))

end CategoryTheory.GradedObject.Monoidal
