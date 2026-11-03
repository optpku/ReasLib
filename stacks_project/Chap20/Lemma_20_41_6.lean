/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived.Hom
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/- Lemma 20.41.6 is the source-faithful ringed-space specialization: `L` and `M` are arbitrary
derived objects and `Lc`, `Ic` are chosen representatives, with `Ic` K-injective. -/

variable {X : RingedSpace.{u}} (U : Opens X.carrier)

/- The source-facing `K↾[U]` target is owned by the same leaf; downstream proofs should not
reconstruct the endpoint transports from `derivedObjIsoRestricted`. -/

end AlgebraicGeometry.RingedSpace
