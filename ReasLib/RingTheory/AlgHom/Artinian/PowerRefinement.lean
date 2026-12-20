/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Artinian.PowerRefinement

@[expose] public section

/-!
# Artinian power refinements of algebra homomorphisms

This file lifts the presentation-independent ring-homomorphism refinement to
an algebra-compatible diagram.  The ring maps and their mathematical
properties remain owned by `RingHom.Artinian.PowerRefinement`; this wrapper
stores only the additional scalar structure and its source compatibility.
-/

universe u v w x

namespace AlgHom.Artinian

/-- An algebra-compatible lift of a ring-homomorphism Artinian power
refinement.  Only the additional scalar structure and compatibility are
stored here. -/
@[stacks 07FI "algebra-compatible local Artinian power refinement datum"]
structure PowerRefinement
    {k : Type u} {D : Type v} {T : Type w}
    [CommRing k] [CommRing D] [CommRing T] [Algebra k D] [Algebra k T]
    (f : D →ₐ[k] T) (t : T) where
  /-- The presentation-independent underlying ring-map refinement. -/
  toRingHom : RingHom.Artinian.PowerRefinement.{v, w, x} f.toRingHom t
  /-- The base-algebra structure on the intermediate algebra. -/
  instAlgebra : Algebra k toRingHom.mid
  /-- The source ring map respects the chosen base-algebra structure. -/
  fromSource_commutes : ∀ r : k,
    toRingHom.fromSource (algebraMap k D r) =
      algebraMap k toRingHom.mid r

attribute [instance] PowerRefinement.instAlgebra
attribute [stacks 07FI "underlying ring-homomorphism power refinement"]
  PowerRefinement.toRingHom

namespace PowerRefinement

variable {k : Type u} {D : Type v} {T : Type w}
variable [CommRing k] [CommRing D] [CommRing T] [Algebra k D] [Algebra k T]
variable {f : D →ₐ[k] T} {t : T}

/-- Build an algebra-compatible refinement from its underlying ring-map
refinement and scalar compatibility. -/
def of
    (P : RingHom.Artinian.PowerRefinement.{v, w, x} f.toRingHom t)
    [Algebra k P.mid]
    (hscalar : ∀ r : k,
      P.fromSource (algebraMap k D r) = algebraMap k P.mid r) :
    PowerRefinement.{u, v, w, x} f t where
  toRingHom := P
  instAlgebra := inferInstance
  fromSource_commutes := hscalar

/-- The positive exponent selected by the underlying ring-map refinement. -/
abbrev exponent (P : PowerRefinement.{u, v, w, x} f t) : ℕ+ :=
  P.toRingHom.exponent

/-- The intermediate Artinian local algebra of a scalar-compatible
refinement. -/
abbrev mid (P : PowerRefinement.{u, v, w, x} f t) :=
  P.toRingHom.mid

/-- The source algebra homomorphism of a scalar-compatible refinement. -/
def fromSource (P : PowerRefinement.{u, v, w, x} f t) : D →ₐ[k] P.mid where
  toRingHom := P.toRingHom.fromSource
  commutes' := P.fromSource_commutes

namespace fromSource

end fromSource

namespace toTarget

end toTarget

end PowerRefinement

end AlgHom.Artinian
