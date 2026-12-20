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
public import Mathlib.Algebra.CharP.Algebra
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal
public import ReasLib.RingTheory.RingHom.PowerImage
public import ReasLib.RingTheory.Smooth.EssSmooth

@[expose] public section

/-!
# Artinian power refinements of ring homomorphisms

This leaf owns the presentation-independent ring-map core of positive-power
refinement. The data type itself imposes only the assumptions needed by its
fields; endpoint Artinian and local hypotheses enter only the existence and
locality API.
-/

universe u v w

namespace RingHom.Artinian

/-- An essentially smooth Artinian-local refinement of a ring map that
captures a positive power of a chosen target element. -/
@[stacks 07FI "local Artinian power refinement datum"]
structure PowerRefinement
    {D : Type u} {T : Type v} [CommRing D] [CommRing T]
    (f : D →+* T) (t : T) where
  /-- The positive exponent captured by the refinement. -/
  exponent : ℕ+
  /-- The intermediate Artinian local ring. -/
  mid : Type w
  /-- The commutative-ring structure on the intermediate ring. -/
  instCommRing : CommRing mid
  /-- The intermediate ring is Artinian. -/
  instArtinian : IsArtinianRing mid
  /-- The intermediate ring is local. -/
  instLocal : IsLocalRing mid
  /-- The map from the source to the intermediate ring. -/
  fromSource : D →+* mid
  /-- The map from the intermediate ring to the target. -/
  toTarget : mid →+* T
  /-- The refinement maps factor the original map. -/
  factor : toTarget.comp fromSource = f
  /-- The first refinement map is essentially smooth. -/
  smooth : fromSource.EssSmooth
  /-- The second refinement map is flat. -/
  flat : toTarget.Flat
  /-- The chosen power of the target element lies in the intermediate image. -/
  power_mem : PowerImage.InRange toTarget t exponent

attribute [instance] PowerRefinement.instCommRing PowerRefinement.instArtinian
  PowerRefinement.instLocal

namespace PowerRefinement

variable {D : Type u} {T : Type v} [CommRing D] [CommRing T]
variable {f : D →+* T} {t : T}

/-- Build an Artinian power refinement directly from its two maps and the
factorization, smoothness, flatness, and power-range conditions. -/
def ofMaps {B : Type w} [CommRing B] [IsArtinianRing B] [IsLocalRing B]
    (e : ℕ+) (g : D →+* B) (h : B →+* T)
    (hfactor : h.comp g = f) (hsmooth : g.EssSmooth) (hflat : h.Flat)
    (hpower : PowerImage.InRange h t e) :
    PowerRefinement.{u, v, w} f t where
  exponent := e
  mid := B
  instCommRing := inferInstance
  instArtinian := inferInstance
  instLocal := inferInstance
  fromSource := g
  toTarget := h
  factor := hfactor
  smooth := hsmooth
  flat := hflat
  power_mem := hpower

namespace mid

end mid

namespace fromSource

end fromSource

namespace toTarget

end toTarget

end PowerRefinement

end RingHom.Artinian
