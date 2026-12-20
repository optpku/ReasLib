/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Category/ModuleCat/Basic.lean
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Nontriviality under equivalences of module categories
-/

@[expose] public section

instance CategoryTheory.Equivalence.nontrivialModuleTransfer {R S : Type*} [Ring R] [Ring S]
    (e : ModuleCat R ≌ ModuleCat S) (M : ModuleCat R) [h : Nontrivial M] :
    Nontrivial (e.functor.obj M) := by
  by_contra! inst1
  have hM : Limits.IsZero M := Functor.id_obj M ▸ CategoryTheory.Iso.isZero_iff
    (e.unitIso.app M)|>.2 <| Functor.map_isZero e.inverse <| ModuleCat.isZero_of_subsingleton <|
    e.functor.obj M
  exact (@not_nontrivial M <| ModuleCat.subsingleton_of_isZero hM) h
