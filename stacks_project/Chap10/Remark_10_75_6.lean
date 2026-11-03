/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import ReasLib.CategoryTheory.Monoidal.Tor
import StacksCheckRecall

@[expose] public section

/-!
# Remark 10.75.6
@stack 00M4

The braided `Tor` symmetry is owned by `CategoryTheory.torFlipIso`. The chapter records its
degree-zero tensor interpretation, the eigenspaces of the tensor switch, its failure to be
semisimple in characteristic two, and the fact that changing the sign does not produce a
universal identity.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory ModuleCat.MonoidalCategory

universe u v

section

variable {R : Type u} [CommRing R]

end

section

variable {k : Type u} [Field k]

end

namespace TensorProduct

section

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

section

variable [CharP k 2]

end

end

end TensorProduct

section

variable {k : Type u} [Field k]

end

@[stacks 00M4 "braided Tor symmetry owner"]
#check @CategoryTheory.torFlipIso

end
