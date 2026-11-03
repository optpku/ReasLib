/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.Morphism
import StacksCheckRecall

/-!
# Morphisms between formal spectra

A morphism of affine formal algebraic spaces `spf B hB ⟶ spf A hA` over `S`
is uniquely of the form `spfMap φ` for a continuous `S`-algebra map
`φ : A →+* B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineFormalAlgebraicSpace

universe u

/- Lemma 87.9.10: Let `S` be a scheme. Let `A`, `B` be weakly admissible
topological rings over `S`. Any morphism `f : spf B hB ⟶ spf A hA` of affine
formal algebraic spaces over `S` is equal to `spfMap φ hφ h_over` for a unique
continuous `S`-algebra map `φ : A →+* B`. -/

