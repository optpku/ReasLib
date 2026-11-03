/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.AffineBaseChangeProperties
import StacksCheckRecall

/-!
# Transfer of morphism properties under affine base change

With the notation and assumptions of Lemma 88.30.1, corresponding structure
morphisms under canonical affine base change are quasi-compact, quasi-separated,
separated, proper, or finite if and only if their counterparts are so.
More generally, this holds for every fpqc-local-on-the-target morphism property
containing identities.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AffineFormalAlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.completionAlong

universe u

/- Lemma 88.30.2: A homomorphism of Noetherian rings inducing an isomorphism
on adic completions preserves and reflects quasi-compactness, quasi-separatedness,
separatedness, properness and finiteness under canonical base change on locally
finite type algebraic spaces that are isomorphisms away from the ideal's
vanishing locus. -/

