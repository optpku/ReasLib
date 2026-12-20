/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Coinvariants of a module over a monoid algebra

Coinvariants are the quotient by the coefficient-ring span of the action relations.
The coefficient ring need not be commutative.
-/

@[expose] public section

noncomputable section

universe u v w x

open scoped MonoidAlgebra

namespace MonoidAlgebra

variable (Λ : Type u) (G : Type v) (P : Type w)
variable [Ring Λ] [Monoid G] [AddCommGroup P]
variable [Module (Λ[G]) P] [Module Λ P]

/-- The relation submodule spanned by the differences `single g 1 • p - p`. -/
def Coinvariants.ker : Submodule Λ P :=
  Submodule.span Λ
    (Set.range fun gp : G × P ↦ (single gp.1 (1 : Λ) : Λ[G]) • gp.2 - gp.2)

/-- The coinvariants of a monoid-algebra module are the quotient by its action relations. -/
def Coinvariants : Type w :=
  P ⧸ Coinvariants.ker Λ G P

namespace Coinvariants

/-- Coinvariants inherit the additive group structure of the quotient. -/
instance instAddCommGroup : AddCommGroup (Coinvariants Λ G P) :=
  inferInstanceAs (AddCommGroup (P ⧸ ker Λ G P))

/-- Coinvariants inherit the coefficient-ring module structure of the quotient. -/
instance instModule : Module Λ (Coinvariants Λ G P) :=
  inferInstanceAs (Module Λ (P ⧸ ker Λ G P))

/-- The canonical coefficient-linear quotient map to coinvariants. -/
def mk : P →ₗ[Λ] Coinvariants Λ G P :=
  Submodule.mkQ (ker Λ G P)

end Coinvariants

end MonoidAlgebra
