/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ExtAnnihilation
public import ReasLib.RingTheory.AdicCompletion.RigSmooth
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Derived
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Jacobian

/-!
# Characterization of rig-smooth algebras

Rig-smoothness of a topologically finite type algebra is equivalent to Ext-annihilation
of the completed naive cotangent complex, factorization through the Jacobian,
and existence of a finite Jacobian cover.
-/

@[expose] public section

universe u

open CategoryTheory
open Algebra.NaiveCotangent.Adic
open scoped PrimeSpectrum

