/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.AlgHom.Factorisation
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal
public import ReasLib.RingTheory.Smooth.EssSmooth

@[expose] public section

/-!
# Artinian local factorisations of algebra homomorphisms

This file attaches Artinian-local, essentially smooth, and flat structure to
the arbitrary-universe factorisation owner `AlgHom.Factorisation.Through`.
It is independent of polynomial presentations and quotient constructions.
-/

universe u v w x

namespace AlgHom.Factorisation

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable {f : A →ₐ[R] B}

/-- An arbitrary-universe factorisation through an Artinian local algebra,
with an essentially smooth source map and a flat target map. -/
@[stacks 07FH "Artinian local algebra factorisation"]
structure Artinian (f : A →ₐ[R] B) where
  /-- The intermediate algebra. -/
  mid : Type x
  /-- The commutative-ring structure on the intermediate algebra. -/
  instCommRing : CommRing mid
  /-- The base-algebra structure on the intermediate algebra. -/
  instAlgebra : Algebra R mid
  /-- The underlying arbitrary-universe triangle. -/
  base : Through f mid
  /-- The intermediate algebra is Artinian. -/
  instArtinian : IsArtinianRing mid
  /-- The intermediate algebra is local. -/
  instLocal : IsLocalRing mid
  /-- The source map is essentially smooth. -/
  smooth : base.fromSource.toRingHom.EssSmooth
  /-- The target map is flat. -/
  flat : base.toTarget.toRingHom.Flat

attribute [instance] Artinian.instCommRing Artinian.instAlgebra
  Artinian.instArtinian Artinian.instLocal

namespace Artinian

/-- Attach Artinian-local, smooth, and flat properties to an existing
arbitrary-universe factorisation. -/
def of {M : Type x} [CommRing M] [Algebra R M]
    [IsArtinianRing M] [IsLocalRing M]
    (F : Through f M) (smooth : F.fromSource.toRingHom.EssSmooth)
    (flat : F.toTarget.toRingHom.Flat) : Artinian.{u, v, w, x} f where
  mid := M
  instCommRing := inferInstance
  instAlgebra := inferInstance
  base := F
  instArtinian := inferInstance
  instLocal := inferInstance
  smooth := smooth
  flat := flat

/-- Build an Artinian local factorisation directly from its two maps and
their mathematical properties. -/
def ofMaps {M : Type x} [CommRing M] [Algebra R M]
    [IsArtinianRing M] [IsLocalRing M]
    (fromSource : A →ₐ[R] M) (toTarget : M →ₐ[R] B)
    (factor : toTarget.comp fromSource = f)
    (smooth : fromSource.toRingHom.EssSmooth)
    (flat : toTarget.toRingHom.Flat) : Artinian.{u, v, w, x} f :=
  Artinian.of (Through.ofMaps fromSource toTarget factor) smooth flat

/-- The source map of an Artinian local factorisation. -/
abbrev fromSource (F : Artinian.{u, v, w, x} f) : A →ₐ[R] F.mid :=
  F.base.fromSource

/-- The target map of an Artinian local factorisation. -/
abbrev toTarget (F : Artinian.{u, v, w, x} f) : F.mid →ₐ[R] B :=
  F.base.toTarget

namespace mid

end mid

namespace fromSource

end fromSource

namespace toTarget

end toTarget

end Artinian

end AlgHom.Factorisation
