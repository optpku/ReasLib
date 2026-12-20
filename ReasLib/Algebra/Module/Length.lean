/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Natural-valued length and finiteness of finite-length modules

`Module.length` takes values in `ℕ∞` because arbitrary modules may have infinite
length.  This file supplies the natural-valued specialization selected by Mathlib's
canonical Noetherian and Artinian module typeclasses, together with the bridges needed
for induction on length and for recovering `Module.Finite`.
-/

@[expose] public section

noncomputable section

universe u v w

namespace Module

variable (R : Type u) (M : Type v)
variable [Ring R] [AddCommGroup M] [Module R M]
variable [IsNoetherian R M] [IsArtinian R M]

/-- The length of a Noetherian Artinian module, as a natural number. -/
@[stacks 0BJ6 "natural-valued finite module length"]
noncomputable def natLength : ℕ :=
  WithTop.untop (Module.length R M) Module.length_ne_top

variable {R M}
variable {N : Type w} [AddCommGroup N] [Module R N]
variable [IsNoetherian R N] [IsArtinian R N]

variable {P : Type*} [AddCommGroup P] [Module R P]
variable [IsNoetherian R P] [IsArtinian R P]

section Torsion

variable (R : Type u) (M : Type v)
variable [CommRing R] [AddCommGroup M] [Module R M]
variable [IsNoetherian R (Submodule.torsion R M)]
variable [IsArtinian R (Submodule.torsion R M)]

/-- The natural-valued length of a torsion submodule when that submodule has finite length. -/
@[stacks 0BJ6 "natural-valued torsion length"]
noncomputable def torsionNatLength : ℕ :=
  Module.natLength R (Submodule.torsion R M)

variable [IsDomain R]

end Torsion

end Module

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module

namespace Module

variable {R : Type u} {M : Type v}
variable [Ring R] [AddCommGroup M] [Module R M]

end Module

namespace Submodule

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Submodule
