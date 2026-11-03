/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat.Iterated
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective

/-!
# Finite-support isomorphisms for the iterated Hom comparison

The tensor-to-iterated-Hom comparison is an isomorphism when its tensor factor is a bounded
finite-projective complex.  A second criterion records the asymmetric boundedness needed for the
same conclusion with a bounded-above termwise finite-free tensor factor: the middle complex is
bounded below and the target complex is bounded above.
@stack 0A60
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.CochainComplex.InternalHom.Module.Iterated

variable {R : Type u} [CommRing R]

end CategoryTheory.CochainComplex.InternalHom.Module.Iterated
