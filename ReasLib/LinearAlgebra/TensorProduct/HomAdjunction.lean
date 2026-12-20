/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/LinearAlgebra/TensorProduct/Tower.lean
-/

module

public import Mathlib.Tactic.ScopedNS
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import ReasLib.Algebra.Algebra.Tower.RestrictScalars
public import ReasLib.Algebra.Module.LinearMap.ToAddMonoidHom
import ReasLib.Tactic.StacksAttribute

/-! ## Tower law of tensor products -/

add_to_stacks 00D2 TensorProduct.AlgebraTensorModule.assoc
add_to_stacks 05G4 LinearMap.baseChange

@[expose] public section

open scoped TensorProduct

/-! ### Tensor-hom adjunction across a ring map (Stacks 08YQ)

For `R → S`, `S`-modules `M`, `N` and an `R`-module `P`, the tag asserts
`Hom_R(M ⊗_S N, P) = Hom_S(M, Hom_R(N, P))`.

Use `open scoped TensorProduct.HomSource` for the action of `S` on `Hom_R(N, P)`
by precomposition. This transports the `DomMulAct` action along `RingEquiv.toOpposite`.
The inverse uses
`TensorProduct.liftAddHom` and the balancing law supplied by `S`-linearity.
-/

namespace TensorProduct

variable {R S M N P : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  [AddCommGroup P] [Module R P]

/-- `S` acts on `Hom_R(N, P)` through the source: `(s • f) n = f (s • n)`.

Open `TensorProduct.HomSource` to act by precomposition. -/
@[instance_reducible]
def homSourceModule : Module S (N →ₗ[R] P) :=
  fast_instance% Module.compHom (N →ₗ[R] P) (RingEquiv.toOpposite _ |>.toRingHom : S →+* Sᵈᵐᵃ)

scoped[TensorProduct.HomSource] attribute [instance] TensorProduct.homSourceModule
open scoped TensorProduct.HomSource

@[simp]
theorem homSourceModule_smul_apply (s : S) (f : N →ₗ[R] P) (n : N) : (s • f) n = f (s • n) := rfl

noncomputable section

/-- Currying: an `R`-linear map out of `M ⊗_S N` is `S`-linear in the first slot. -/
@[simps]
def tensorHomCurry (f : M ⊗[S] N →ₗ[R] P) : M →ₗ[S] (N →ₗ[R] P) where
  toFun m := f ∘ₗ (TensorProduct.mk S M N m).restrictScalars R
  map_add' m m' := by ext n; simp
  map_smul' s m := by ext n; simp

/-- `tensorHomCurry` bundled as an `S`-linear map.

Both linearity laws hold definitionally for the action by precomposition. -/
@[simps]
def tensorHomCurryL : (M ⊗[S] N →ₗ[R] P) →ₗ[S] (M →ₗ[S] (N →ₗ[R] P)) where
  toFun := tensorHomCurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Uncurrying, via `TensorProduct.liftAddHom`: the balancing hypothesis is `g`'s `S`-linearity. -/
def tensorHomUncurry (g : M →ₗ[S] (N →ₗ[R] P)) : M ⊗[S] N →ₗ[R] P where
  toFun := TensorProduct.liftAddHom {
    toFun m := (g m).toAddMonoidHom
    map_zero' := by simp
    map_add' := by simp [LinearMap.add_toAddMonoidHom]} (by simp)
  map_add' := map_add _
  map_smul' r x := by
    induction x with
    | tmul m n => simp [TensorProduct.smul_tmul', IsScalarTower.map_smul]
    | add x y hu hv => simp [hu, hv]

/-- **Stacks 08YQ**: `Hom_R(M ⊗_S N, P) = Hom_S(M, Hom_R(N, P))` for `S`-modules `M`, `N` and an
`R`-module `P`.

The action of `S` is by precomposition on both sides, through `M ⊗[S] N` on the left
and `Hom_R(N, P)` on the right. -/
@[stacks 08YQ]
noncomputable def tensorHomAdjEquiv : (M ⊗[S] N →ₗ[R] P) ≃ₗ[S] (M →ₗ[S] (N →ₗ[R] P)) where
  __ := tensorHomCurryL
  invFun := tensorHomUncurry
  left_inv _ := LinearMap.ext fun x ↦ TensorProduct.inductionOn x (fun _ _ ↦ rfl) <| by
    simp +contextual
  right_inv _ := rfl

end

end TensorProduct
