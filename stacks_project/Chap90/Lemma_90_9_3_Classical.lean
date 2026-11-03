/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Classical

/-!
# The classical base object of `CompleteLocalAlgCat`

In the classical case, the base is initial among complete local algebras.
The structure morphisms and initiality API are available from their mathematical owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ArtinianLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k] [IsClassical Λ k]

namespace CompleteLocalAlgCat

#check (CompleteLocalAlgCat.classical : CompleteLocalAlgCat Λ k)
#check (CompleteLocalAlgCat.classical_carrier :
  (classical : CompleteLocalAlgCat Λ k).carrier = Λ)

end CompleteLocalAlgCat
