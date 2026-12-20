/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Module/LinearMap/End.lean
  StacksCore/RingTheory/Morita/End.lean
-/

module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Conjugation of double endomorphism rings and balanced modules
-/

@[expose] public section

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (l : M ≃ₗ[R] N)

/-- conjugation of endomorphisms by a linear equivalence -/
@[simps]
def LinearEquiv.conj' (f : Module.End (Module.End R M) M) :
    Module.End (Module.End R N) N where
  toFun x := l (f (l.symm x))
  map_smul' g x := by
    simp only [Module.End.smul_def, RingHom.id_apply]
    let L := l.symm.toLinearMap ∘ₗ g ∘ₗ l.toLinearMap
    have := f.map_smul L (l.symm x)
    simp only [Module.End.smul_def, LinearMap.coe_comp, coe_coe, Function.comp_apply,
      apply_symm_apply, L] at this
    simp [this]
  map_add' := by simp

/-- A LinearEquiv from `M` to `N` induces an AddEquiv from `End (End R M) M` to `End (End R N)` -/
@[simps]
def LinearEquiv.conjAddEquiv (l : M ≃ₗ[R] N) :
    Module.End (Module.End R M) M ≃+ Module.End (Module.End R N) N where
  toFun := l.conj'
  map_add' _ _ := by ext; simp
  invFun g := l.symm.conj' g
  left_inv f := by ext; simp
  right_inv g := by ext; simp

section

variable (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M]

/-- Scalar multiplication, viewed as a left linear map into the double endomorphism ring. -/
@[simps]
def Module.toDoubleEnd : A →ₗ[A] Module.End (Module.End A M) M where
  toFun := Module.toModuleEnd (Module.End A M) M
  map_add' := map_add _
  map_smul' a b := LinearMap.ext fun x ↦ mul_smul a b x

/-- A module is balanced when every endomorphism commuting with all linear
endomorphisms is scalar multiplication. -/
class Module.IsBalanced : Prop where
  surjective : Function.Surjective (Module.toDoubleEnd A M)

namespace Module.IsBalanced

instance self : IsBalanced A A where
  surjective f := by
    refine ⟨f 1, LinearMap.ext fun x ↦ ?_⟩
    change f 1 * x = f x
    simpa [Module.End.smul_def] using (f.map_smul (LinearMap.mulRight A x) 1).symm

variable {M} {N : Type*} [AddCommMonoid N] [Module A N]

theorem of_linearEquiv (e : M ≃ₗ[A] N) (h : IsBalanced A M) : IsBalanced A N := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨a, ha⟩ := h.surjective (e.conjAddEquiv.symm f)
  refine ⟨a, LinearMap.ext fun n ↦ ?_⟩
  have eq := congrArg e (LinearMap.congr_fun ha (e.symm n))
  change e (a • e.symm n) = e (e.symm (f (e (e.symm n)))) at eq
  simpa using eq

theorem congr (e : M ≃ₗ[A] N) : IsBalanced A M ↔ IsBalanced A N :=
  ⟨of_linearEquiv A e, of_linearEquiv A e.symm⟩

/-- The density theorem gives balancedness when the module is finite over its
endomorphism ring. -/
theorem of_finite (R X : Type*) [Ring R] [AddCommGroup X] [Module R X]
    [IsSemisimpleModule R X] [Module.Finite (Module.End R X) X] : IsBalanced R X :=
  ⟨Module.Finite.toModuleEnd_moduleEnd_surjective⟩

end Module.IsBalanced

end
