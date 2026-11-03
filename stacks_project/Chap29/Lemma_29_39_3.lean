/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ProjectiveSpace
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.39.3: for a locally finite type morphism `f : X ⟶ S` and an ample invertible
module `L` on `X`, every sufficiently high tensor power of `L` is the pullback of the
tautological module along an immersion over `S` into a finite relative projective space. -/

