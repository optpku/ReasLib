/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid.Functor
public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The underlying functor of the stupid filtration

Forgetting the filtration on the canonical stupid filtration recovers the
original cochain complex.  This leaf packages that objectwise fact as a
functor-level natural isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Stupid

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace underlyingIso

end underlyingIso

namespace underlyingNatIso

end underlyingNatIso

end CategoryTheory.CochainComplex.Stupid

end
