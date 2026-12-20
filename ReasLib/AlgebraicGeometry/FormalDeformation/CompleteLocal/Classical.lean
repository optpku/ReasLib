/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Instances

/-!
# The classical complete local base algebra

When the base is complete local and its residue field is identified with `k`,
it is an initial object of the category of complete local algebras over it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ArtinianLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

/-- The complete local base algebra with its canonical classical residue identification. -/
noncomputable def classical [IsClassical Λ k] : CompleteLocalAlgCat Λ k :=
  of Λ IsClassical.residueFieldIso

/-- The carrier of the classical complete local base algebra is the base ring. -/
theorem classical_carrier [IsClassical Λ k] :
    (classical : CompleteLocalAlgCat Λ k).carrier = Λ := rfl

end CompleteLocalAlgCat
