/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv.AlternatingFace
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv.NormalizedMoore
public import Mathlib.Algebra.Homology.QuasiIso

/-!
@stack 019T

# Simplicial homotopy equivalences and quasi-isomorphisms

The alternating-face and normalized Moore complexes send a simplicial homotopy equivalence to a
chain-homotopy equivalence.  The standard chain-complex morphism-property inclusion then makes
both images quasi-isomorphisms.
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open AlgebraicTopology

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A]
variable {U V : SimplicialObject A} {f : U ⟶ V}

section AlternatingFace

variable [Preadditive A] [CategoryWithHomology A]

namespace homotopyEquivalences.alternatingFace

end homotopyEquivalences.alternatingFace

namespace HomotopyEquiv

namespace alternatingFace

end alternatingFace

end HomotopyEquiv

end AlternatingFace

section NormalizedMoore

variable [Abelian A]

namespace homotopyEquivalences.normalizedMoore

end homotopyEquivalences.normalizedMoore

namespace HomotopyEquiv

namespace normalizedMoore

end normalizedMoore

end HomotopyEquiv

end NormalizedMoore

end CategoryTheory.SimplicialObject
