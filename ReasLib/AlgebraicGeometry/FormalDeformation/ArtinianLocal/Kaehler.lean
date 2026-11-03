/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.RingTheory.Kaehler.ExtendedConormal

/-!
# Kähler comparison maps for residue-identified Artinian local algebras

Morphisms induce canonical maps on residue-field tensors of Kähler differentials
and on the images of the extended conormal differentials.
-/

@[expose] public section

open CategoryTheory KaehlerDifferential
open scoped TensorProduct

universe u

namespace ArtinianLocalAlgCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

noncomputable section

namespace Hom

end Hom

end

end ArtinianLocalAlgCat
