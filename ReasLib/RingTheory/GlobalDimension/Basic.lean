/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Global Dimension of Rings

This module owns the ring-level formulation of a uniform bound on the projective
dimensions of modules. The ambient module-theoretic predicate remains
`HasProjectiveDimensionLE`; the declarations here package its uniform ring-level
counterparts.
-/

open CategoryTheory

universe u v

section

variable (R : Type u) [Ring R]

/-- A ring has global dimension at most `n` when every module over it has projective dimension
at most `n`. -/
@[stacks 00O6]
class HasGlobalDimensionLE (n : ℕ) : Prop where
  /-- Every `R`-module has projective dimension at most `n`. -/
  hasProjectiveDimensionLE (M : ModuleCat.{u} R) : HasProjectiveDimensionLE M n

/-- A ring has finite global dimension when there is a uniform finite bound on
the projective dimensions of all of its modules. -/
@[stacks 00O6]
class IsFiniteGlobalDimensionRing : Prop where
  /-- There is a finite uniform bound on the projective dimensions of all `R`-modules. -/
  exists_bound : ∃ n : ℕ, HasGlobalDimensionLE R n

namespace HasGlobalDimensionLE

end HasGlobalDimensionLE

/-- The least uniform projective-dimension bound of a ring of finite global
dimension. -/
@[stacks 00O6]
noncomputable def globalDimension [IsFiniteGlobalDimensionRing R] : ℕ :=
  sInf { n : ℕ | HasGlobalDimensionLE R n }

end
