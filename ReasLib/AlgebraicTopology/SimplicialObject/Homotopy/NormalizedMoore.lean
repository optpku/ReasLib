/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.AlternatingFace
public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019S

# Normalized Moore complexes and simplicial homotopy

The normalized Moore complex is connected to the alternating-face complex by
the canonical inclusion and retraction. This leaf gives the resulting explicit
transport of a simplicial homotopy, together with its zigzag-relation form.
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : SimplicialObject A} {a b : U ⟶ V}

namespace homotopyRel.normalizedMoore

end homotopyRel.normalizedMoore

namespace NormalizedMooreComplex

end NormalizedMooreComplex

namespace Homotopy

namespace normalizedMoore

end normalizedMoore

end Homotopy

end CategoryTheory.SimplicialObject

open CategoryTheory

namespace AlgebraicTopology.normalizedMooreComplex

end AlgebraicTopology.normalizedMooreComplex
