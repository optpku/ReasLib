/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RepresentationTheory.Matrix

@[expose] public section

open Matrix

universe u v w

namespace Matrix.GeneralLinearGroup

/- Conjugacy of `GL n R`-valued representations. -/
#check (Matrix.GeneralLinearGroup.IsConjugate :
  ∀ {G : Type u} {n : Type v} {R : Type w} [Group G] [DecidableEq n] [Fintype n]
    [CommRing R], (G →* GL n R) → (G →* GL n R) → Prop)

/- Pointwise characterization of conjugacy. -/

/- The representation on `n → R` attached to a matrix representation. -/
#check (Matrix.GeneralLinearGroup.toRepresentation :
  ∀ {G : Type u} {n : Type v} {R : Type w} [Group G] [DecidableEq n] [Fintype n]
    [CommRing R], (G →* GL n R) → Representation R G (n → R))

/- Computation of the matrix-to-representation adapter. -/

/- Absolute irreducibility after scalar extension. -/
#check (Matrix.GeneralLinearGroup.IsAbsolutelyIrreducible :
  ∀ {G : Type u} {n : Type v} {k : Type w} [Group G] [DecidableEq n] [Fintype n]
    [Field k], (G →* GL n k) → Prop)

/- Characterization of absolute irreducibility. -/

end Matrix.GeneralLinearGroup
