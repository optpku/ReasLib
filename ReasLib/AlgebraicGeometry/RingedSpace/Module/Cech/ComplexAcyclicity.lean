/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Cofinal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Acyclic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basiswise acyclicity for complexes of module sheaves

The property in this file separates the reusable cohomological input from any particular Cech
comparison construction.  It records acyclicity of the terms, differential cokernels, and
cohomology objects of a complex, together with finite-intersection stability of an indexed family
of opens.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} {ι : Type u}

namespace BasiswiseAcyclic

end BasiswiseAcyclic

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

/-- The expanded source-facing form of `BasiswiseAcyclic`, using ordinary cohomology of the
underlying additive sheaves. -/
@[stacks 08C2 "underlying sheaf basiswise acyclicity for a complex"]
def UnderlyingBasiswiseAcyclic (𝒰 : ι → Opens X.carrier)
    (K : CochainComplex X.Modules ℤ) (B : Set (Opens X.carrier)) : Prop :=
  (∀ p : ℕ, ∀ σ : Fin (p + 1) → ι, (⨅ a, 𝒰 (σ a)) ∈ B) ∧
    (∀ ⦃U : Opens X.carrier⦄, U ∈ B → ∀ p : ℕ, 0 < p → ∀ q : ℤ,
      IsZero (((moduleUnderlyingSheaf X).obj (K.X q)).H' p U)) ∧
    (∀ ⦃U : Opens X.carrier⦄, U ∈ B → ∀ p : ℕ, 0 < p → ∀ q : ℤ,
      IsZero (((moduleUnderlyingSheaf X).obj
        (Limits.cokernel (K.d (q - 1) q))).H' p U)) ∧
    ∀ ⦃U : Opens X.carrier⦄, U ∈ B → ∀ p : ℕ, 0 < p → ∀ q : ℤ,
      IsZero (((moduleUnderlyingSheaf X).obj (K.homology q)).H' p U)

namespace BasiswiseAcyclic

end BasiswiseAcyclic

end AlgebraicGeometry.RingedSpace.ModuleCech
