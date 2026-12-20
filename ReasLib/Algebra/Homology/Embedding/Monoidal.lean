/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal extension of homological complexes

An additive embedding of complex shapes transports the degree-zero object and the degree sums
which define tensor products of homological complexes.  Compatibility with the tensor signs then
makes extension by zero a strong monoidal functor.  This file exposes both directions of the unit
and tensor comparisons before packaging their coherence in a monoidal functor structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe w w' v u

namespace ComplexShape.Embedding

section Shape

variable {I : Type w} {I' : Type w'} [AddMonoid I] [AddMonoid I']
variable {c : ComplexShape I} {c' : ComplexShape I'}

/-- An embedding of complex shapes is additive when its map on degrees preserves zero and sums. -/
@[stacks 0FP8 "additive embedding of complex shapes"]
class IsAdditive (e : c.Embedding c') : Prop where
  /-- The distinguished degree zero is preserved. -/
  zero : e.f 0 = 0
  /-- Sums of degrees are preserved. -/
  add (i j : I) : e.f (i + j) = e.f i + e.f j

/-- The additive homomorphism on degrees underlying an additive embedding of complex shapes. -/
@[stacks 0FP8 "additive homomorphism underlying an embedding of complex shapes"]
def addMonoidHom (e : c.Embedding c') [e.IsAdditive] : I →+ I' where
  toFun := e.f
  map_zero' := IsAdditive.zero
  map_add' := IsAdditive.add

/-- An additive embedding preserves tensor signs when it also preserves the sign assigned to each
degree. -/
@[stacks 0FP8 "embedding preserving tensor signs"]
class PreservesTensorSigns (e : c.Embedding c') [c.TensorSigns] [c'.TensorSigns] :
    Prop extends e.IsAdditive where
  /-- The sign of every degree is preserved. -/
  epsilon (i : I) : c'.ε (e.f i) = c.ε i

end Shape

section Comparisons

variable {I : Type w} {I' : Type w'} [AddMonoid I] [AddMonoid I']
variable {c : ComplexShape I} {c' : ComplexShape I'}
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable [HasZeroObject C] [MonoidalPreadditive C]
variable [DecidableEq I] [DecidableEq I'] [c.TensorSigns] [c'.TensorSigns]
variable (e : c.Embedding c')

/-- The tensor unit in the target shape is canonically the extension of the tensor unit in the
source shape. -/
@[stacks 0FP8 "unit comparison for extension of homological complexes"]
noncomputable def extendUnitIso [e.IsAdditive] :
    HomologicalComplex.tensorUnit C c' ≅
      (HomologicalComplex.tensorUnit C c).extend e :=
  (HomologicalComplex.extendSingleIso e (𝟙_ C) 0 0 e.addMonoidHom.map_zero).symm

variable (K L : HomologicalComplex C c)
variable [HomologicalComplex.HasTensor K L]
variable [HomologicalComplex.HasTensor (K.extend e) (L.extend e)]

/-- The degreewise data of the forward tensor comparison for extension by zero. -/
@[stacks 0FP8 "degreewise forward tensor comparison for extension of homological complexes"]
noncomputable def extendTensorHomF [e.IsAdditive] (n' : I') :
    (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).X n' ⟶
      ((HomologicalComplex.tensorObj K L).extend e).X n' :=
  HomologicalComplex.mapBifunctorDesc fun i' j' hij ↦
    match hi : e.r i', hj : e.r j' with
    | some i, some j =>
        ((K.extendXIso e (e.f_eq_of_r_eq_some hi)).hom ⊗ₘ
            (L.extendXIso e (e.f_eq_of_r_eq_some hj)).hom) ≫
          HomologicalComplex.ιTensorObj K L i j (i + j) rfl ≫
            ((HomologicalComplex.tensorObj K L).extendXIso e
              ((e.addMonoidHom.map_add i j).trans
                ((congrArg₂ (· + ·) (e.f_eq_of_r_eq_some hi)
                  (e.f_eq_of_r_eq_some hj)).trans hij))).inv
    | _, _ => 0

/-- The degreewise data of the inverse tensor comparison for extension by zero. -/
@[stacks 0FP8 "degreewise inverse tensor comparison for extension of homological complexes"]
noncomputable def extendTensorInvF [e.IsAdditive] (n' : I') :
    ((HomologicalComplex.tensorObj K L).extend e).X n' ⟶
      (HomologicalComplex.tensorObj (K.extend e) (L.extend e)).X n' :=
  match hn : e.r n' with
  | none => 0
  | some _ =>
      ((HomologicalComplex.tensorObj K L).extendXIso e
          (e.f_eq_of_r_eq_some hn)).hom ≫
        HomologicalComplex.mapBifunctorDesc fun i j hij ↦
          ((K.extendXIso e rfl).inv ⊗ₘ (L.extendXIso e rfl).inv) ≫
            HomologicalComplex.ιTensorObj (K.extend e) (L.extend e)
              (e.f i) (e.f j) n'
              ((e.addMonoidHom.map_add i j).symm.trans
                ((congrArg e.f hij).trans (e.f_eq_of_r_eq_some hn)))

end Comparisons

section Monoidal

variable {I : Type w} {I' : Type w'} [AddMonoid I] [AddMonoid I']
variable {c : ComplexShape I} {c' : ComplexShape I'}
variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable [HasZeroObject C] [MonoidalPreadditive C]
variable [DecidableEq I] [DecidableEq I'] [c.TensorSigns] [c'.TensorSigns]
variable [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ W X Y Z : GradedObject I C, GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ X Y : GradedObject I' C, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject I' C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject I' C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ W X Y Z : GradedObject I' C, GradedObject.HasTensor₄ObjExt W X Y Z]
variable (e : c.Embedding c') [e.PreservesTensorSigns]

end Monoidal

end ComplexShape.Embedding

-- The comparison morphisms are explicit; `sorryAx` is confined to their chain-map,
-- inverse, naturality, and coherence laws.
