/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.FlatCover
import StacksCheckRecall

/-!
# Detection of monomorphisms, epimorphisms, and isomorphisms in QCoh

On an algebraic stack, a morphism of quasi-coherent modules is a monomorphism,
epimorphism, or isomorphism if and only if each small-étale restriction along
a jointly surjective family of flat objects is so.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

noncomputable section

universe u v

/- Lemma 103.4.2 (1): monomorphisms are detected by small-étale restrictions
along a jointly surjective family of flat objects. -/

/- Lemma 103.4.2 (2): epimorphisms are detected by small-étale restrictions
along a jointly surjective family of flat objects. -/

/- Lemma 103.4.2 (3): isomorphisms are detected by small-étale restrictions
along a jointly surjective family of flat objects. -/

