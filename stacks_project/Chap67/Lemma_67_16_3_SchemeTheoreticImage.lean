/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.QuasiCompact
public import stacks_project.Chap67.Definition_67_8_2_QuasiCompact
public import stacks_project.Chap67.Definition_67_14_4_Subscheme
public import stacks_project.Chap67.Definition_67_18_1_Dominant
public import stacks_project.Chap67.Lemma_67_16_4_SchemeTheoreticImage
public import stacks_project.Chap67.Lemma_67_28_12_IdealSheaf

/-!
# Quasi-compact scheme-theoretic images

If `f : X ⟶ Y` is quasi-compact, the kernel ideal `Hom.idealSheafSubobject f`
is quasi-coherent, `f` factors through the closed subspace it cuts out, this
factorization is a scheme-theoretic image, and the image is stable under étale
base change and dominant onto its closed subspace.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

end Hom

namespace IsSchemeTheoreticImage

end IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicSpace
