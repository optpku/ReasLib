/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.RingTheory.Etale.StandardEtale
public import ReasLib.RingTheory.Etale.Point
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale points realizing finite separable residue extensions

This leaf realizes a finite separable extension of the residue field at a prime by a
pointed etale extension.  The constructed algebra and selected prime remain
available through `PrimeSpectrum.EtalePoint`.

@stack 00UD
-/

@[expose] public section

universe u v

open Polynomial
open scoped Polynomial

namespace PrimeSpectrum.EtalePoint

end PrimeSpectrum.EtalePoint
