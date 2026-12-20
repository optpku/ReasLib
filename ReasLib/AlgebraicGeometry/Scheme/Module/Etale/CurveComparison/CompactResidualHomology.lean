/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCoinvariants
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CharacterHomologyEvaluation
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Quotient representatives for compact residual homology

Given a surjective continuous homomorphism `Γ → Q`, `CompactResidualHomology.lift`
chooses a representative in `Γ` for each element of `Q`. In the exact-sequence
setting for residual homology, the kernel of this homomorphism is the image
of the preceding group map `G → Γ`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace CompactResidualHomology
variable (Λ G Γ Q : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)

variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)

include hexact

variable (hsurj : Function.Surjective ψ)

/-- A representative of a quotient element chosen through the given surjective homomorphism. -/
def lift (q : Q) : Γ := Function.surjInv hsurj q

end CompactResidualHomology
