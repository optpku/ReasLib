/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.AlternatingCoface
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.HomotopyEquiv
public import Mathlib.Algebra.Homology.QuasiIso

/-!
@stack 0FKK

# Cosimplicial homotopy equivalences and quasi-isomorphisms

Alternating coface and normalized cochain complexes carry product-free cosimplicial homotopy
equivalences to chain-homotopy equivalences. The canonical inclusion of that morphism property
into quasi-isomorphisms gives property-level, structured, and pointwise consumer APIs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open AlgebraicTopology

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]
variable {U V : CosimplicialObject A} {f : U ⟶ V}

section AlternatingCoface

variable [Preadditive A] [CategoryWithHomology A]

namespace homotopyEquivalences.alternatingCoface

end homotopyEquivalences.alternatingCoface

namespace HomotopyEquiv.alternatingCoface

end HomotopyEquiv.alternatingCoface

end AlternatingCoface

section NormalizedCochain

variable [Abelian A]

namespace homotopyEquivalences.normalizedCochain

end homotopyEquivalences.normalizedCochain

namespace HomotopyEquiv.normalizedCochain

end HomotopyEquiv.normalizedCochain

end NormalizedCochain

section Canonical

variable [Abelian A]
namespace homotopyEquivalences.degenerate.normalized

end homotopyEquivalences.degenerate.normalized

namespace HomotopyEquiv.degenerate.normalized

end HomotopyEquiv.degenerate.normalized

namespace IsHomotopyEquivalence.degenerate.normalized

end IsHomotopyEquivalence.degenerate.normalized

end Canonical

end CategoryTheory.CosimplicialObject
