/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flat closed subschemes

Flat closed subschemes are classified by their closed supports that are stable under
generalization, and morphisms whose ranges lie in such supports factor through them.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The ideal sheaf of sections whose germs vanish at every point of `Z`: the largest ideal
sheaf contained in the family `U ↦ ⋂_{x ∈ Z ∩ U} ker (Γ(X, U) → 𝒪_{X,x})`. This keeps the
nilpotents along `Z`, unlike the vanishing ideal defining its reduced induced structure. -/
noncomputable def germVanishing {X : Scheme.{u}} (Z : Set X) : X.IdealSheafData :=
  ofIdeals fun U ↦
    ⨅ x : {x : X // x ∈ Z ∧ x ∈ U.1}, RingHom.ker (X.presheaf.germ U.1 x.1 x.2.2).hom

end AlgebraicGeometry.Scheme.IdealSheafData
