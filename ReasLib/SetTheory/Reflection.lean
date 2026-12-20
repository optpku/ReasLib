/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.ModelTheory.Substructures

/-!
# Reflection of set-theoretic formulas

The first-order language of set theory has a single binary relation symbol for
membership, interpreted by membership on `ZFSet`. Each set determines a
substructure whose elements are the members of that set. A formula is reflected
by the set if its truth in the substructure agrees with its truth in `ZFSet`
for every assignment of its free variables from the substructure.
-/

@[expose] public section

universe u v w

noncomputable section

namespace FirstOrder

namespace Language

/-- The type of relations for the language of set theory, consisting of a single binary membership
relation. -/
inductive setTheoryRel : ℕ → Type
  | mem : setTheoryRel 2
  deriving DecidableEq

/-- The language of set theory, consisting of a single binary membership relation. -/
protected def setTheory : Language := ⟨fun _ => Empty, setTheoryRel⟩
  deriving IsRelational

/-- The membership relation symbol in the language of set theory. -/
abbrev mem : Language.setTheory.Relations 2 := .mem

end Language

end FirstOrder

namespace ZFSet

open FirstOrder FirstOrder.Language.Structure
open Order
open scoped ZFSet

/-- The language of set theory is interpreted on `ZFSet` by native membership. -/
instance instSetTheoryStructure : Language.setTheory.Structure ZFSet.{u} where
  RelMap | .mem => fun x ↦ x 0 ∈ x 1

/-- The `Language.setTheory`-substructure with carrier `M`. Relativization of a formula to `M` is
satisfaction in this substructure. -/
def toSubstructure (M : ZFSet.{u}) : Language.setTheory.Substructure ZFSet.{u} where
  carrier := M
  fun_mem {_} f := isEmptyElim f

/-- A formula `φ` is reflected by `M` when, for every tuple from `M`, satisfaction of `φ` in
`ZFSet` agrees with satisfaction in `M.toSubstructure`. -/
def Reflects {α : Type v} (M : ZFSet.{u}) (φ : Language.setTheory.Formula α) : Prop :=
  ∀ v : α → M.toSubstructure, φ.Realize (M.toSubstructure.subtype ∘ v) ↔ φ.Realize v

end ZFSet
