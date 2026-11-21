module

public import Mathlib.GroupTheory.HNNExtension

/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

public section

universe u

set_option autoImplicit false

variable {G : Type u} [Group G] {A B : Subgroup G}

namespace HNNExtension

section

variable (φ : A ≃* B)

private noncomputable def swapHom : HNNExtension G B A φ.symm →* HNNExtension G A B φ :=
  HNNExtension.lift HNNExtension.of (HNNExtension.t⁻¹) HNNExtension.inv_t_mul_of

private theorem swapHom_symm_comp_swapHom :
    MonoidHom.comp (swapHom φ) (swapHom φ.symm) = MonoidHom.id (HNNExtension G A B φ) := by
  apply HNNExtension.hom_ext
  · ext g
    change
      HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ HNNExtension.inv_t_mul_of
          (HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ HNNExtension.inv_t_mul_of
            (HNNExtension.of g)) =
        HNNExtension.of g
    rw [HNNExtension.lift_of, HNNExtension.lift_of]
  · change swapHom φ (swapHom φ.symm HNNExtension.t) = HNNExtension.t
    rw [show swapHom φ.symm HNNExtension.t = HNNExtension.t⁻¹ by
      change
        HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ HNNExtension.inv_t_mul_of
            HNNExtension.t =
          HNNExtension.t⁻¹
      rw [HNNExtension.lift_t]]
    change
      HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ HNNExtension.inv_t_mul_of
          HNNExtension.t⁻¹ =
        HNNExtension.t
    rw [map_inv, HNNExtension.lift_t]
    simp

/-- The canonical stable-letter inversion equivalence between the two HNN-extension conventions.
It fixes the embedded base group and sends the stable letter to its inverse. -/
noncomputable def swapEquiv : HNNExtension G B A φ.symm ≃* HNNExtension G A B φ :=
  { toFun := swapHom φ
    invFun := swapHom φ.symm
    left_inv := fun x ↦
      congrArg (fun f : HNNExtension G B A φ.symm →* HNNExtension G B A φ.symm ↦ f x)
        (swapHom_symm_comp_swapHom φ.symm)
    right_inv := fun x ↦
      congrArg (fun f : HNNExtension G A B φ →* HNNExtension G A B φ ↦ f x)
        (swapHom_symm_comp_swapHom φ)
    map_mul' := fun x y ↦ map_mul (swapHom φ) x y }

/-- Stable-letter inversion fixes the image of each base-group element. -/
@[simp] theorem swapEquiv_of (g : G) : swapEquiv φ (HNNExtension.of g) = HNNExtension.of g := by
  change
    HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ HNNExtension.inv_t_mul_of
        (HNNExtension.of g) =
      HNNExtension.of g
  rw [HNNExtension.lift_of]

/-- Stable-letter inversion sends the stable letter of the swapped extension to the inverse
of the stable letter of the target extension. -/
@[simp] theorem swapEquiv_t :
    swapEquiv φ (HNNExtension.t : HNNExtension G B A φ.symm) =
      (HNNExtension.t : HNNExtension G A B φ)⁻¹ := by
  change swapHom φ HNNExtension.t = HNNExtension.t⁻¹
  rw [swapHom, HNNExtension.lift_t]

/-- The inverse of the subgroup-swap equivalence fixes the image of each base-group element. -/
@[simp] theorem swapEquiv_symm_of (g : G) :
    (swapEquiv φ).symm (HNNExtension.of g) = HNNExtension.of g := by
  change
    HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ HNNExtension.inv_t_mul_of
        (HNNExtension.of g) =
      HNNExtension.of g
  rw [HNNExtension.lift_of]

/-- The inverse of the subgroup-swap equivalence sends the stable letter to the inverse
of the stable letter of the swapped extension. -/
@[simp] theorem swapEquiv_symm_t :
    (swapEquiv φ).symm (HNNExtension.t : HNNExtension G A B φ) =
      (HNNExtension.t : HNNExtension G B A φ.symm)⁻¹ := by
  change swapHom φ.symm HNNExtension.t = HNNExtension.t⁻¹
  rw [swapHom, HNNExtension.lift_t]

end

end HNNExtension

namespace HNNExtension.NormalWord.ReducedWord

section

variable (φ : A ≃* B)

/-- Evaluate a reduced word for the subgroup order `B, A` in `HNNExtension G A B φ`
by taking its product in the swapped extension and applying stable-letter inversion. -/
@[expose] noncomputable def toHNNExtension (w : ReducedWord G B A) : HNNExtension G A B φ :=
  HNNExtension.swapEquiv φ (w.prod φ.symm)

end

/-- Two reduced words with equal evaluations in the HNN extension have the same ordered
list of stable-letter exponents, hence the same number of stable letters and the same sign
at each position. -/
theorem map_fst_eq_of_toHNNExtension_eq {φ : A ≃* B}
    (w₁ w₂ : ReducedWord G B A) (hprod : w₁.toHNNExtension φ = w₂.toHNNExtension φ) :
    w₁.toList.map Prod.fst = w₂.toList.map Prod.fst := by
  -- Transport equality back through stable-letter inversion and use uniqueness
  -- of the exponent list for native reduced-word products.
  refine (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ.symm ?_).1
  exact (HNNExtension.swapEquiv φ).injective hprod

end HNNExtension.NormalWord.ReducedWord
