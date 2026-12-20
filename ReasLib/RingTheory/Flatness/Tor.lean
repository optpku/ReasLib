/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.IdealTensor
public import ReasLib.RingTheory.Ideal.Tensor.Principal

/-!
# Flatness Criteria Through `Tor`

@stack 00M5
@stack 051C

This leaf owns the `Tor`-vanishing criteria for `Module.Flat`.  The derived-functor expressions
remain explicit, while the declarations live with the property they characterize rather than in a
particular categorical construction namespace.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]

/-- A flat module has vanishing `Tor_{n + 1}` against every module. -/
@[stacks 00M5 "flatness and Tor vanishing"]
theorem isZero_tor_succ (hM : Module.Flat R M) (n : ℕ) (N : ModuleCat R) :
    IsZero
      (((CategoryTheory.Tor (ModuleCat R) (n + 1)).obj (ModuleCat.of R M)).obj N) := by
  letI : Module.Flat R M := hM
  let F := (tensoringLeft (ModuleCat R)).obj (ModuleCat.of R M)
  let P := CategoryTheory.projectiveResolution N
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (n + 1))
  change IsZero (((F.mapHomologicalComplex _).obj P.complex).homology (n + 1))
  have hEx : (F.mapHomologicalComplex _).obj P.complex |>.ExactAt (n + 1) := by
    exact (P.complex_exactAt_succ n).map F
  exact hEx.isZero_homology

end Module.Flat
