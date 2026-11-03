/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation

/-!
# Separating closed subsets of prime spectra

This leaf converts disjointness of a closed subset from the closure of a
spectrum image into an ideal equation and an element-level separator.

@stack 07M3
-/

@[expose] public section

open Topology PrimeSpectrum
open scoped PrimeSpectrum

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

