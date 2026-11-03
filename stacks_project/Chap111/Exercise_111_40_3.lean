/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Affine
public import ReasLib.RingTheory.PicardGroup.Ideal
public import ReasLib.RingTheory.PicardGroup.Invertible
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u v

section Affine

variable {R : CommRingCat.{u}} (M : ModuleCat R)

/- Exercise 111.40.3 (1): an invertible 𝒪_X-module on an affine scheme Spec A corresponds to an
A-module which is finite, projective, and locally free of rank 1, hence flat and finitely
presented. -/

variable [Module.Invertible R M]

variable {L : (Spec R).Modules} 

end Affine

section AlgebraicConsequences

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Invertible R M]

#synth Module.Finite R M
#synth Module.Projective R M

#synth Module.Flat R M
#check (Module.finitePresentation_of_projective R M : Module.FinitePresentation R M)

end AlgebraicConsequences

section IdealRealization

variable {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Invertible R M]

/- Exercise 111.40.3 (2): if A is a domain and M is such a module, then M is isomorphic as an
A-module to an ideal I ⊆ A such that I A_p is principal for every prime p. -/

end IdealRealization
