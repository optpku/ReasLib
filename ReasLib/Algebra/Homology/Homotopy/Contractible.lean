/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Contractible homological complexes

This file isolates the shape-independent notion of a contractible homological complex.  A
specific construction should expose its contraction as data; the propositions `ExactAt` and
`Acyclic` are downstream consequences of that data.

@stack 019C
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace HomologicalComplex

variable {V : Type u} [Category.{v} V] [Preadditive V]
variable {ι : Type w} {c : ComplexShape ι}

/-- A homological complex is contractible when its identity is homotopic to zero. -/
@[stacks 019C "contractible homological complex"]
def Contractible (K : HomologicalComplex V c) : Prop :=
  Nonempty (Homotopy (𝟙 K) 0)

namespace Contractible

end Contractible
end HomologicalComplex

namespace Homotopy

variable {V : Type u} [Category.{v} V] [Preadditive V]
variable {ι : Type w} {c : ComplexShape ι}

/-- A zero homological complex has a canonical contraction. -/
@[stacks 019C "contraction of a zero homological complex"]
noncomputable def contractionOfIsZero {K : HomologicalComplex V c}
    (hK : IsZero K) :
    Homotopy (𝟙 K) (0 : K ⟶ K) :=
  Homotopy.ofEq (hK.eq_of_src (𝟙 K) 0)

namespace equivZero

end equivZero

end Homotopy

namespace HomotopyEquiv

variable {V : Type u} [Category.{v} V] [Preadditive V]
variable {ι : Type w} {c : ComplexShape ι}

end HomotopyEquiv
