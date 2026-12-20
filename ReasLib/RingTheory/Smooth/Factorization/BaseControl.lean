/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.AlgHom.Factorisation
public import ReasLib.RingTheory.Smooth.SingularLocus

@[expose] public section

/-!
# Base-ideal control on finite factorisations

This leaf owns finite-presentation factorisations whose midpoint singular
ideal contains the extension of a prescribed ideal of the base ring.
-/

universe u v w

namespace AlgHom.Factorisation.Finite

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- A finite factorisation with singular-ideal control by an ideal of the
base ring. -/
@[stacks 07CR "finite factorisation with base-ideal control"]
structure BaseControl (f : A →ₐ[R] B) (I : Ideal R) where
  /-- The underlying finite-presentation factorisation. -/
  base : AlgHom.Factorisation.Finite f
  /-- The extended base ideal lies in the singular ideal of the midpoint. -/
  singularIdeal_le :
    Ideal.map (algebraMap R base.mid) I ≤ Algebra.singularIdeal R base.mid

namespace BaseControl

variable {f : A →ₐ[R] B} {I J : Ideal R}

/-- The finitely presented midpoint of a base-controlled factorisation. -/
abbrev mid (F : BaseControl f I) := F.base.mid

/-- The source map of a base-controlled factorisation. -/
noncomputable abbrev fromSource (F : BaseControl f I) : A →ₐ[R] F.mid :=
  F.base.fromSource

/-- The target map of a base-controlled factorisation. -/
noncomputable abbrev toTarget (F : BaseControl f I) : F.mid →ₐ[R] B :=
  F.base.toTarget

/-- Attach base-ideal control to a finite factorisation. -/
def of (F : AlgHom.Factorisation.Finite f)
    (hI : Ideal.map (algebraMap R F.mid) I ≤ Algebra.singularIdeal R F.mid) :
    BaseControl f I where
  base := F
  singularIdeal_le := hI

/-- Attach base-ideal control to a factorisation with a finitely presented
midpoint. -/
def ofFactorisation (F : f.Factorisation)
    [Algebra.FinitePresentation R F.mid]
    (hI : Ideal.map (algebraMap R F.mid) I ≤ Algebra.singularIdeal R F.mid) :
    BaseControl f I :=
  of (AlgHom.Factorisation.Finite.of F) hI

/-- Build a base-controlled factorisation directly from its midpoint maps. -/
noncomputable def ofMaps
    {C : Type (max u v w)} [CommRing C] [Algebra R C]
    [Algebra.FinitePresentation R C]
    (g : A →ₐ[R] C) (h : C →ₐ[R] B) (hfactor : h.comp g = f)
    (hI : Ideal.map (algebraMap R C) I ≤ Algebra.singularIdeal R C) :
    BaseControl f I :=
  of (AlgHom.Factorisation.Finite.ofMaps g h hfactor) hI

end BaseControl

end AlgHom.Factorisation.Finite
