/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Length

/-!
# Multiplicities of irreducible components

The multiplicity of an irreducible component of a locally Noetherian scheme is the length of the
ambient local ring at the component's generic point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The multiplicity of an irreducible component is the length of the ambient local ring at its
generic point. -/
noncomputable def irreducibleComponentMultiplicity (X : Scheme.{u}) [IsLocallyNoetherian X]
    (Z : irreducibleComponents X) : ℕ :=
  (Module.length (X.presheaf.stalk Z.2.1.genericPoint)
    (X.presheaf.stalk Z.2.1.genericPoint)).toNat

end AlgebraicGeometry.Scheme
