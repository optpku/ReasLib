/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# The actual relative-Proj base-change morphism on points

On quasi-compact tests the maps transport genuine quadruples in the two
directions. On arbitrary tests they use the specified compatible systems over
quasi-compact opens. No compactness hypothesis is imposed on the test scheme
of the resulting natural isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X X' : AlgebraicSpace S} (g : X' ⟶ X)
variable {𝒜 𝒜'}  

set_option backward.isDefEq.respectTransparency false in
private theorem points_ext_qc {Y : AlgebraicSpace S} (T : Over S)
    {x y : Y.functorOfPoints.obj (op T)}
    (h : ∀ (V : T.left.Opens) [CompactSpace V.toScheme],
      Y.functorOfPoints.map (op (Scheme.openOverι T V)) x =
        Y.functorOfPoints.map (op (Scheme.openOverι T V)) y) : x = y := by
  have hcover :
      Sieve.ofArrows (fun V : T.left.affineOpens ↦ Scheme.openOver T (V : T.left.Opens))
        (fun V ↦ Scheme.openOverι T (V : T.left.Opens)) ∈ (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _
      (T.left.openCoverOfIsOpenCover (fun V : T.left.affineOpens ↦ (V : T.left.Opens))
        (iSup_affineOpens_eq_top T.left)).mem_grothendieckTopology
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp Y.isSheaf
  apply (hs.isSheafFor _ hcover).isSeparatedFor.ext
  rintro Z f ⟨V⟩
  exact h V

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
