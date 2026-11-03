/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.Morphism
public import stacks_project.Chap87.Definition_87_9_9_Spf

/-!
# Functoriality of the formal spectrum

A continuous `S`-algebra map `φ : A →+* B` of weakly admissible rings induces
a morphism `spfMap φ : spf B hB ⟶ spf A hA` of sheaves over `S`, compatible
with the affine stages `Spec(B ⧸ J) ⟶ Spec(A ⧸ I)` whenever `φ(I) ⊆ J`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/- The morphism `Spec(B ⧸ J) ⟶ Spec(A ⧸ I)` over `S` induced by an `S`-algebra
map `φ : A →+* B` with `φ(I) ⊆ J`. -/

/- The underlying scheme morphism of `stageMap` is `Spec.map` of the induced
quotient homomorphism. -/

/- The morphism `spf B hB ⟶ spf A hA` induced by a continuous `S`-algebra map
`φ : A →+* B`. -/

/- For weak ideals `I ⊂ A` and `J ⊂ B` with `φ(I) ⊆ J`, the stage square
`Spec(B ⧸ J) ⟶ Spec(A ⧸ I)` over `spf B hB ⟶ spf A hA` commutes. -/

end AlgebraicGeometry.AffineFormalAlgebraicSpace
