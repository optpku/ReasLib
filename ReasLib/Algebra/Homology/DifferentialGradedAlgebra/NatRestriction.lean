/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.Embedding.UpNat
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra

/-!
# Restricting integer-indexed chain DGAs to natural degrees

This leaf owns the generic forgetful bridge from an integer-indexed chain DGA to its
natural-degree chain complex.  Tate resolutions and powered Koszul systems use the same
restriction, so the embedding and its functoriality belong below either construction.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The canonical embedding of natural chain degrees into integer chain degrees. -/
abbrev natEmbedding :
    ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  ComplexShape.embeddingDownNatInt

namespace Hom

variable {A B C : ChainDGAlgebra.{u, v} R}

end Hom

end ChainDGAlgebra
