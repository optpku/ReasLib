/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.AffineBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite.Fpqc

/-!
# Morphism properties under affine base change

A homomorphism of Noetherian rings inducing an isomorphism on adic completions
preserves and reflects fpqc-local morphism properties containing identities
on locally finite type algebraic spaces that are isomorphisms away from the
ideal's vanishing locus.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.completionAlong

end AlgebraicGeometry.AlgebraicSpace.completionAlong
