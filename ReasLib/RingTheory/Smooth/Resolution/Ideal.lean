/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Smooth.Factorization.Avoids

@[expose] public section

/-!
# Singular resolutions along target ideals

The reusable owner is indexed by an arbitrary target ideal.  A resolution at
a prime is the specialization to the underlying prime ideal; no point data is
needed to store the finite factorisation or its singular-ideal comparisons.
-/

universe u v w

namespace AlgHom

variable {R : Type u} {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ]
variable [Algebra R A] [Algebra R Λ]

namespace Factorisation.Finite

/-- A finite-presentation factorisation which enlarges the transported
singular ideal and whose new singular ideal avoids a prescribed target ideal. -/
@[stacks 07F7 "singular resolution along an ideal"]
structure Resolution (φ : A →ₐ[R] Λ) (J : Ideal Λ)
    extends AlgHom.Factorisation.Finite.Avoids φ J where
  /-- The original transported singular ideal is retained. -/
  singularIdeal_le :
    φ.singularIdealIn ≤ toAvoids.toTarget.singularIdealIn

namespace Resolution

variable {φ : A →ₐ[R] Λ} {J K : Ideal Λ}

/-- The finitely presented midpoint of a singular resolution. -/
abbrev mid (W : Resolution φ J) := W.toAvoids.mid

/-- The finite-presentation factorisation underlying a singular resolution. -/
abbrev factorisation (W : Resolution φ J) := W.toAvoids.base

/-- The source map of a singular resolution. -/
noncomputable abbrev fromSource (W : Resolution φ J) : A →ₐ[R] W.mid :=
  W.toAvoids.fromSource

/-- The target map of a singular resolution. -/
noncomputable abbrev toTarget (W : Resolution φ J) : W.mid →ₐ[R] Λ :=
  W.toAvoids.toTarget

/-- Attach the two singular-ideal comparisons to a finite factorisation. -/
def of (F : AlgHom.Factorisation.Finite φ)
    (singularIdeal_le : φ.singularIdealIn ≤ F.toTarget.singularIdealIn)
    (not_le : ¬ F.toTarget.singularIdealIn ≤ J) : Resolution φ J :=
  { toAvoids := Avoids.of F not_le
    singularIdeal_le := singularIdeal_le }

/-- Attach singular-resolution data to a categorical factorisation with a
finitely presented midpoint. -/
def ofFactorisation (F : φ.Factorisation)
    [Algebra.FinitePresentation R F.mid]
    (singularIdeal_le : φ.singularIdealIn ≤ F.toTarget.singularIdealIn)
    (not_le : ¬ F.toTarget.singularIdealIn ≤ J) : Resolution φ J :=
  of (Factorisation.Finite.of F) singularIdeal_le not_le

/-- Promote an avoiding factorisation once its singular ideal contains that
of the original map. -/
def ofAvoids (F : Avoids φ J)
    (singularIdeal_le : φ.singularIdealIn ≤ F.toTarget.singularIdealIn) :
    Resolution φ J :=
  { toAvoids := F
    singularIdeal_le := singularIdeal_le }

end Resolution

end Factorisation.Finite

end AlgHom
