/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/PiTensorProduct.lean
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.PiTensorProduct

/-! # Algebra morphisms from finite tensor products -/

@[expose] public section

open TensorProduct

namespace PiTensorProduct
variable (R : Type*) {ι : Type*} (A : ι → Type*)
  [CommSemiring R] [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]

variable {R A} in
theorem singleAlgHom_commute [DecidableEq ι] {i j : ι} {x : A i} {y : A j} (hij : i ≠ j) :
    Commute (singleAlgHom (R := R) (A := A) i x) (singleAlgHom (R := R) (A := A) j y) := by
  simp [commute_iff_eq, (Pi.mulSingle_commute hij x y).eq]

theorem tprod_eq_noncommProd_singleAlgHom [Fintype ι] [DecidableEq ι] (x : ∀ i, A i) :
    tprod R x = Finset.univ.noncommProd (fun i ↦ singleAlgHom (R := R) (A := A) i (x i)) fun _ _ _ _ ↦ singleAlgHom_commute := by
  simp_rw [singleAlgHom_apply, MonoidHom.mulSingle_apply]
  rw [← tprod_noncommProd (hx := fun _ _ _ _ h ↦ Pi.mulSingle_commute h ..),
    Finset.noncommProd_mulSingle]

theorem iSup_range_singleAlgHom_eq_top [Finite ι] [DecidableEq ι] : ⨆ i, (singleAlgHom (R := R) (A := A) i).range = ⊤ := by
  have := Fintype.ofFinite ι
  rw [eq_top_iff, ← Subalgebra.toSubmodule.le_iff_le, Algebra.top_toSubmodule,
    ← span_tprod_eq_top, Submodule.span_le, Set.range_subset_iff]
  rintro x
  rw [tprod_eq_noncommProd_singleAlgHom]
  exact Submonoid.noncommProd_mem _ _ _ _ fun i _ ↦ le_iSup (singleAlgHom (R := R) (A := A) · |>.range) i ⟨_, rfl⟩

variable {R A} {S : Type*} [CommSemiring S] [Algebra R S] [Fintype ι]

/-- Generalizes `Algebra.TensorProduct.productMap`. -/
def productMap (f : ∀ i, A i →ₐ[R] S) : (⨂[R] i, A i) →ₐ[R] S :=
  liftAlgHom (.compLinearMap (.mkPiAlgebra R ι S) (f ·)) (by simp) <| by
    simp [Finset.prod_mul_distrib]

variable (f : ∀ i, A i →ₐ[R] S)

@[simp] theorem productMap_tmul (x : ∀ i, A i) :
    productMap f (tprod _ x) = ∏ i, f i (x i) := by simp [productMap]

@[simp] theorem productMap_singleAlgHom [DecidableEq ι] (i : ι) (x : A i) :
    productMap f (singleAlgHom (R := R) (A := A) i x) = f i x := by
  simp [Pi.mulSingle, Function.update, apply_dite]

@[simp] theorem productMap_comp_singleAlgHom [DecidableEq ι] (i : ι) :
    (productMap f).comp (singleAlgHom (R := R) (A := A) i) = f i := by
  ext x
  exact productMap_singleAlgHom f i x

theorem range_productMap : (productMap f).range = ⨆ i, (f i).range := by
  classical
  simp only [← Algebra.map_top, ← iSup_range_singleAlgHom_eq_top, le_antisymm_iff, iSup_le_iff,
    Subalgebra.map_le]
  simp_rw [Algebra.map_top]
  exact ⟨fun i x _ ↦ le_iSup (f · |>.range) i ⟨x, (productMap_singleAlgHom f i x).symm⟩,
    fun i x _ ↦ ⟨singleAlgHom (R := R) (A := A) i x,
      le_iSup (singleAlgHom (R := R) (A := A) · |>.range) i ⟨x, rfl⟩,
      productMap_singleAlgHom f i x⟩⟩

end PiTensorProduct
