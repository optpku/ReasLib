/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.FiniteFreeResolution
public import ReasLib.Algebra.Homology.ChainComplex.Bounded
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution

/-!
# Bounded free resolutions

This leaf owns bounded free- and finite-free-resolution predicates for modules.  The underlying
support condition is `ChainComplex.IsBoundedLE`, so it remains available independently of
augmentations, resolutions, and module structure.  Local-ring and Noetherian hypotheses belong
to existence and comparison results in downstream commutative-algebra leaves.  The finite-free
chain-complex predicate is deliberately separate from the recursive module-level
`Module.HasLengthFiniteFreeResolution`; the latter is a finite-syzygy condition, not a bounded
augmented-complex witness.
@stack 064P
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainComplex

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {F : ChainComplex (ModuleCat R) ℕ}

namespace FreeResolution

/-- A module admits a free resolution of length at most `d`. -/
@[stacks 0CXD "free resolution of bounded length"]
def HasLengthLE
    (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] (d : ℕ) : Prop :=
  ∃ (F : ChainComplex (ModuleCat R) ℕ) (π : F ⟶ moduleSingle R M),
    IsFreeResolution π ∧ ChainComplex.IsBoundedLE F d

end FreeResolution

namespace FiniteFreeResolution

/-- A module admits a bounded augmented chain-complex resolution by finite free modules of length
at most `d`.

This is the chain-complex/projective-dimension owner.  It is intentionally distinct from
`Module.HasLengthFiniteFreeResolution`: that recursive module predicate has a finite (rather than
finite-free) zero branch and records finite syzygies without a bounded chain-complex witness. -/
@[stacks 0CXD "finite free resolution of bounded length"]
def HasLengthLE
    (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] (d : ℕ) : Prop :=
  ∃ (F : ChainComplex (ModuleCat R) ℕ) (π : F ⟶ moduleSingle R M),
    IsFiniteFreeResolution π ∧ ChainComplex.IsBoundedLE F d

end FiniteFreeResolution

end ChainComplex
