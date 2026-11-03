/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.AwayOne.Restriction
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Gluing

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.ProjectiveLine

variable (k : Type u) [Field k]

/- Example 26.14.4 (Projective line): the canonical projective line, its standard affine cover and
inverse transition coordinates, the affine complement `D₊(Y - X)`, its global sections, and its
nonaffineness. Its standard sections and the points `0`, `∞`, and `1` are explicit data; chart
identifications and their inverses are carried by explicit chart isomorphisms, while the standard
two-chart gluing is the canonical gluing attached to this open cover. -/
@[stacks 01JE "projective line"] #check scheme k
#check toSpec k
@[stacks 01JE "distinguished sections"]
#check zeroSection k
#check infinitySection k
#check oneSection k
#check zeroSection_toSpec k
#check infinitySection_toSpec k
#check oneSection_toSpec k
@[stacks 01JE "two-chart gluing"]
#check charts_cover k
#check standardCover k
#check glueData k
#check fromGlued k
#check gluedIso k

#check chartXIso k
#check chartYIso k
#check chartX_isAffineOpen k
#check chartY_isAffineOpen k

#check Overlap.sectionsIso k

#check XChart.toOverlap k
#check XChart.toOverlapAlgHom k

#check YChart.toOverlap k
#check YChart.toOverlapAlgHom k

#check ProjectiveSpace.globalSectionsComparison k 1

@[stacks 01JE "infinitely many points"]
#check (inferInstance : Infinite (scheme k))
@[stacks 01JE "distinguished points"]
#check zeroPoint k
#check infinityPoint k
#check onePoint k

#check AwayOne.coordinate k
#check AwayOne.ringSectionsIso k

#check AwayOne.xPart k
#check AwayOne.yPart k
/- The indexed localization maps retain their natural algebra-hom structure over the
degree-zero homogeneous coordinate ring; the chart-specific ring maps are their views. -/
#check AwayOne.Part.fromAwayOneAlgHom k
#check AwayOne.Part.fromChartAlgHom k
#check AwayOne.XPart.sectionsIso k
#check AwayOne.XPart.fromAwayOneAlgHom k
#check AwayOne.XPart.fromXChartAlgHom k

#check AwayOne.YPart.sectionsIso k
#check AwayOne.YPart.fromAwayOneAlgHom k
#check AwayOne.YPart.fromYChartAlgHom k

#check XChart.restrictAwayOne k
#check YChart.restrictAwayOne k

end AlgebraicGeometry.ProjectiveLine
