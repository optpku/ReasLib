/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts.Torsor
import StacksCheckRecall

open CategoryTheory
open Functor Fiber ArtinianLocalAlgCat IsLocalRing
open scoped TensorProduct

universe u v w

/- Lemma 90.17.5
For a deformation category, a surjection with maximal-ideal-annihilated kernel
gives every nonempty lift set a torsor under the tangent space tensored with
that kernel, using a chosen residue pushforward.
-/

