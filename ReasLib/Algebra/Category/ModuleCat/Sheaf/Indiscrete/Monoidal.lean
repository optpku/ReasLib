/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Indiscrete
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Topology.Sheaves.Ring.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal module sheaves on indiscrete spaces

For a commutative ring sheaf on a nonempty indiscrete space, generation from the top open is
strong monoidal.  The tensorator is built explicitly from the bilinear universal properties of
module tensor products and module-sheaf tensor products; only naturality and coherence laws are
deferred.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace TopCat.Sheaf.ringSheafOfComm

/-- The section rings of the underlying ring sheaf retain their canonical commutative ring
structure. -/
@[stacks 01BH "commutative sections of an underlying ring sheaf"]
instance commRing {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X)
    (U : (Opens X)ᵒᵖ) : CommRing ((TopCat.Sheaf.ringSheafOfComm O).obj.obj U) :=
  inferInstanceAs (CommRing (O.obj.obj U))

end TopCat.Sheaf.ringSheafOfComm

namespace SheafOfModules.Indiscrete

variable {X : TopCat.{u}} [IndiscreteTopology X] [Nonempty X]
variable (O : TopCat.Sheaf CommRingCat.{u} X)

variable {G H K : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)}

/-- The components of a restriction-compatible bilinear map on an indiscrete space,
reconstructed from its component on the top open. -/
public noncomputable def bilinearMapOfTopApp
    (b : G.val.obj (op (⊤ : Opens X)) →ₗ[O.ringSheafOfComm.obj.obj (op ⊤)]
      H.val.obj (op ⊤) →ₗ[O.ringSheafOfComm.obj.obj (op ⊤)] K.val.obj (op ⊤))
    (U : (Opens X)ᵒᵖ) :
    G.val.obj U →ₗ[O.ringSheafOfComm.obj.obj U]
      H.val.obj U →ₗ[O.ringSheafOfComm.obj.obj U] K.val.obj U :=
  @dite
    (G.val.obj U →ₗ[O.ringSheafOfComm.obj.obj U]
      H.val.obj U →ₗ[O.ringSheafOfComm.obj.obj U] K.val.obj U)
    (U = op (⊤ : Opens X)) (Classical.propDecidable _)
    (fun hU ↦
      Eq.mp
        (congrArg
          (fun V : (Opens X)ᵒᵖ ↦
            G.val.obj V →ₗ[O.ringSheafOfComm.obj.obj V]
              H.val.obj V →ₗ[O.ringSheafOfComm.obj.obj V] K.val.obj V)
          hU).symm
        b)
    (fun _ ↦ 0)

/-- The top-open bilinear map from two generated module sheaves to the generated sheaf of their
module tensor product. -/
noncomputable def tensorBilinearTop
    (M N : ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens X)))) :
    ((ofTopFunctor O.ringSheafOfComm).obj M).val.obj (op ⊤) →ₗ[O.ringSheafOfComm.obj.obj (op ⊤)]
      ((ofTopFunctor O.ringSheafOfComm).obj N).val.obj (op ⊤) →ₗ[O.ringSheafOfComm.obj.obj (op ⊤)]
        ((ofTopFunctor O.ringSheafOfComm).obj (M ⊗ N)).val.obj
          (op ⊤) :=
  ((TensorProduct.mk (O.ringSheafOfComm.obj.obj (op ⊤)) M N).compl₁₂
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) M).hom.hom
      (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) N).hom.hom).compr₂
    (topValueIso (R := TopCat.Sheaf.ringSheafOfComm O) (M ⊗ N)).inv.hom

end SheafOfModules.Indiscrete
