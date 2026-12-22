/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.RingTheory.PicardGroup
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower
public import ReasLib.RingTheory.Polynomial.Equalizer

/-!
# Equal-endpoint Milnor lines

The equal-endpoint polynomial algebra and its clutching-ratio submodules give
an explicit family of invertible scheme modules with sections in both tensor
directions.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.EqualEndpoint

/-- The affine scheme spectrum of the equal-endpoint polynomial algebra. -/
def scheme (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (equalEndpoint k))

/-- The Milnor line of clutching ratio `u`, consisting of polynomials whose
endpoint values have ratio `u`. -/
def milnorLine (k : Type u) [Field k] (u : kˣ) :
    Submodule (equalEndpoint k) (Polynomial k) where
  carrier := {f | f.eval 1 = (u : k) * f.eval 0}
  zero_mem' := by
    change (0 : Polynomial k).eval 1 = (u : k) * (0 : Polynomial k).eval 0
    simp
  add_mem' := by
    intro f g hf hg
    change f.eval 1 = (u : k) * f.eval 0 at hf
    change g.eval 1 = (u : k) * g.eval 0 at hg
    change (f + g).eval 1 = (u : k) * (f + g).eval 0
    simp only [Polynomial.eval_add]
    rw [hf, hg]
    ring
  smul_mem' := by
    intro a f hf
    change f.eval 1 = (u : k) * f.eval 0 at hf
    change ((a : Polynomial k) * f).eval 1 = (u : k) * ((a : Polynomial k) * f).eval 0
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hf]
    have ha : (a : Polynomial k).eval 0 = (a : Polynomial k).eval 1 :=
      (Polynomial.mem_equalEndpoint (R := k) (a : Polynomial k)).mp a.property
    rw [← ha]
    ring

/-- The associated sheaf of a Milnor line on its equal-endpoint scheme. -/
def lineBundle (k : Type u) [Field k] (u : kˣ) : (scheme k).Modules :=
  tilde (ModuleCat.of (CommRingCat.of (equalEndpoint k)) (milnorLine k u))

end AlgebraicGeometry.EqualEndpoint
