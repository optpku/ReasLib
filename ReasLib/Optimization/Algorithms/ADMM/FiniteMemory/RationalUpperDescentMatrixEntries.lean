/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData

/-! Exact rational matrix and LDL factor entries and pivots for the upper-endpoint
memory-two and memory-six ADMM descent certificates. -/

@[expose] public section

set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Descent

/-- The exact descent matrix entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (1570073 / 50000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (13764243 / 500000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-557297 / 25000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-540777 / 20000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-621951 / 12500000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (-13347293 / 500000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (13764243 / 500000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (15185563 / 500000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (-14596299 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-27338337 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (-53578687 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-29237739 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-557297 / 25000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (-14596299 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (611539 / 20000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (5402661 / 250000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (115537 / 20000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (2508869 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-540777 / 20000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-27338337 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (5402661 / 250000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (1543591 / 50000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (38025019 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (8930089 / 500000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-621951 / 12500000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (-53578687 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (115537 / 20000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (38025019 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (1380917 / 10000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (75261887 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (-13347293 / 500000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-29237739 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (2508869 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (8930089 / 500000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (75261887 / 1000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (12024663 / 250000000) := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (13764243 / 15700730) := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-1114594 / 1570073) := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (38829151824285 / 48970039197941) := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-2703885 / 3140146) := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-28531273022730 / 48970039197941) := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (259420977195840713274 / 530348716450435570145) := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-2487804 / 1570073) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-78184861247035 / 48970039197941) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-212020672319235733135 / 106069743290087114029) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-16916465520617849595225445 / 1527767985976737471542111839) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (-13347293 / 15700730) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-45811538680536 / 48970039197941) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-115710965772190992615 / 106069743290087114029) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-1456673815631739426199179305 / 1527767985976737471542111839) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (239836571299365789603312922685 / 24238849574354129458696585542957) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- The exact candidate LDL pivot at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (1570073 / 50000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (48970039197941 / 7850365000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (106069743290087114029 / 9794007839588200000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (1527767985976737471542111839 / 530348716450435570145000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (24238849574354129458696585542957 / 305553597195347494308422367800000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (5379853819125049907609074490384761811 / 1211942478717706472934829277147850000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Descent

/-- The exact descent matrix entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (48457 / 5000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (361183 / 200000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-1573509 / 200000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-90188717 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-1245059 / 200000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (1736851 / 625000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (1267649 / 200000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (71115641 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (-444399 / 50000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-58140087 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (9969 / 1562500) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (344713 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (-340321 / 200000000) := rfl

/-- The exact descent matrix entry at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (-83613429 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (361183 / 200000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (2326569 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (-9368679 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-28110703 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (-98949 / 40000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-40601 / 40000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (14823877 / 2500000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (17891777 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (-1118 / 390625) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-3962361 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (-80509 / 50000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (3921089 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (-237673 / 200000000) := rfl

/-- The exact descent matrix entry at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (-3168877 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-1573509 / 200000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (-9368679 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (1220809 / 100000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (17101019 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-32641 / 40000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-1523163 / 400000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-1006029 / 100000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (-8243429 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (2862671 / 200000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (136161 / 40000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (-221731 / 25000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-733693 / 200000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (311869 / 200000000) := rfl

/-- The exact descent matrix entry at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (959417 / 200000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-90188717 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-28110703 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (17101019 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (15237179 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (43564233 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-1282061 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-152676013 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-58419549 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (171708027 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (4837851 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (-126281 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-16584621 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (1684237 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (12391491 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-1245059 / 200000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (-98949 / 40000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-32641 / 40000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (43564233 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (128829 / 5000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (29674027 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-2272663 / 100000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-199764241 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-284713 / 20000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (31777 / 10000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (2776493 / 100000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (3703 / 781250) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (-148433 / 100000000) := rfl

/-- The exact descent matrix entry at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-66341 / 12500000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (1736851 / 625000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-40601 / 40000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-1523163 / 400000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-1282061 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (29674027 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (109372159 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-1122287 / 100000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-35834377 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-230147 / 50000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (-119833 / 100000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (331351 / 20000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (43961 / 50000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (-1528379 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (-206253 / 100000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (1267649 / 200000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (14823877 / 2500000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-1006029 / 100000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-152676013 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-2272663 / 100000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-1122287 / 100000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (1365427 / 20000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (331630929 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-2256067 / 200000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-103034213 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-744077 / 12500000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (68559081 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (222121 / 25000000) := rfl

/-- The exact descent matrix entry at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (12067 / 3125000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (71115641 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (17891777 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (-8243429 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-58419549 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-199764241 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-35834377 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (331630929 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (35592297 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-539023 / 200000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-17316839 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-1672411 / 100000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-115287 / 100000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (109821 / 50000000) := rfl

/-- The exact descent matrix entry at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (23111 / 100000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (-444399 / 50000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (-1118 / 390625) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (2862671 / 200000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (171708027 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-284713 / 20000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-230147 / 50000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-2256067 / 200000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-539023 / 200000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (1059953 / 25000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (10447 / 50000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-1738871 / 100000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-70996923 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (65587 / 50000000) := rfl

/-- The exact descent matrix entry at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (289291119 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-58140087 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-3962361 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (136161 / 40000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (4837851 / 5000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (31777 / 10000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (-119833 / 100000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-103034213 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-17316839 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (10447 / 50000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (22505237 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (284409 / 100000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-2769939 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-158167 / 100000000) := rfl

/-- The exact descent matrix entry at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-3053 / 2500000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (9969 / 1562500) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (-80509 / 50000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (-221731 / 25000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (-126281 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (2776493 / 100000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (331351 / 20000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-744077 / 12500000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-1672411 / 100000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-1738871 / 100000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (284409 / 100000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (4452737 / 50000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (546913 / 200000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (-1862601 / 100000000) := rfl

/-- The exact descent matrix entry at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-36913489 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (344713 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (3921089 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-733693 / 200000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-16584621 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (3703 / 781250) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (43961 / 50000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (68559081 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-115287 / 100000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-70996923 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-2769939 / 10000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (546913 / 200000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (50577451 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (-5101 / 50000000) := rfl

/-- The exact descent matrix entry at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-3654453 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (-340321 / 200000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (-237673 / 200000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (311869 / 200000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (1684237 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (-148433 / 100000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (-1528379 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (222121 / 25000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (109821 / 50000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (65587 / 50000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-158167 / 100000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (-1862601 / 100000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (-5101 / 50000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (162327 / 20000000) := rfl

/-- The exact descent matrix entry at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (1143097 / 200000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (-83613429 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (-3168877 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (959417 / 200000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (12391491 / 4000000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-66341 / 12500000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (-206253 / 100000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (12067 / 3125000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (23111 / 100000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (289291119 / 20000000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-3053 / 2500000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-36913489 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-3654453 / 2000000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (1143097 / 200000000) := rfl

/-- The exact descent matrix entry at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (172703457 / 20000000000) := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (361183 / 1938280) := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-1573509 / 1938280) := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-790201120689 / 1602505283215) := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-90188717 / 193828000) := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-21911782038629 / 32050105664300) := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (107605988243184152833 / 1801258798608012294860) := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-1245059 / 1938280) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-509260193803 / 320501056643) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-104444050033081078345 / 90062939930400614743) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-552633612309137204533793245450 / 244380308635831600367780529099) := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (1736851 / 6057125) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-14855581722864 / 8012526416075) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-184912069191853486347 / 450314699652003073715) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (9371500924516508572739544307 / 81460102878610533455926843033) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (13436661465967055457994360561684926549 / 45680201956337398791685899970299830450) := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (1267649 / 1938280) := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (9203863380789 / 1602505283215) := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-41238419961390495693 / 90062939930400614743) := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (-5210939914192717788395859000 / 2201624402124609012322347109) := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-1661697784916999796550570953023627970 / 913604039126747975833717999405996609) := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-66311682484360483836523491783328991253900800 / 30280071639901015991910286339751330999268063) := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (71115641 / 193828000) := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (43672786483817 / 32050105664300) := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (971105533367318436541 / 1801258798608012294860) := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-304977268775751254064523475927 / 244380308635831600367780529099) := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-9608537008874688872268096353444319334 / 22840100978168699395842949985149915225) := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-16296062582817093041766404553045504608930266 / 30280071639901015991910286339751330999268063) := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (5156101994307093805249355386854390114442137851983 / 21175784180174225249961522470708279658752936970830) := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (-444399 / 484570) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (-467465028412 / 320501056643) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (104217490789808395870 / 90062939930400614743) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (1457608039850446815584062572700 / 244380308635831600367780529099) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-684200076261880793343874829611849564 / 913604039126747975833717999405996609) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (10175993005438743324551489002084084092290350 / 10093357213300338663970095446583776999756021) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-1474530354636071055560807387462028262501445328681 / 4235156836034845049992304494141655931750587394166) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-4031876824770348812784203722785994623187045655930757370 / 3711006391853556277232687519121676274937000985992354797) := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-58140087 / 193828000) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (13319045963841 / 32050105664300) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (388934111196075280293 / 1801258798608012294860) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (-66846629417298859638875358399 / 162920205757221066911853686066) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (26980267641719859948231998837275012851 / 91360403912674797583371799940599660900) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-14336435554690873958350758645655676483413663 / 60560143279802031983820572679502661998536126) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-63419242693562937785128670248709652022449167359301 / 423515683603484504999230449414165593175058739416600) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (1746755864656797816246216739598891510780588910314576847 / 18555031959267781386163437595608381374685004929961773985) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (-1312792642262924685711441322350494882046443646454024152501647 / 9341864902070513296691169274337064890335544331648086738870250) := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (159504 / 242285) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (-1085077003936 / 320501056643) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (-81247254302337051640 / 90062939930400614743) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (583065795388992718295788212100 / 244380308635831600367780529099) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (2391415681928662090504668765377502602 / 913604039126747975833717999405996609) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (18515224452047428463910643422281441558368400 / 10093357213300338663970095446583776999756021) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (-6410200414956583012682966446588070466328152365649 / 4235156836034845049992304494141655931750587394166) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (-350984553509923164565686071868299786914292412396748620 / 530143770264793753890383931303096610705285855141764971) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-68257605229194073541113074745381298087219359760188827719752 / 186837298041410265933823385486741297806710886632961734777405) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (2845664454500353813324254580011662880353489501682480883375221823325 / 2740108370609360701892022070233899015801918046712152219654236570099) := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (344713 / 38765600) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (2915562879289 / 6410021132860) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-218778711077037368333 / 360251759721602458972) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-295534396548445795077078272435 / 488760617271663200735561058198) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (1354071895359977281745608755889238321 / 18272080782534959516674359988119932180) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (-14397307694793258832477621435188324836500565 / 60560143279802031983820572679502661998536126) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (3692004089417801305494052052723715316105663527418 / 52939460450435563124903806176770699146882342427075) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-3051130933996818111556189949514689345960162889686941568 / 18555031959267781386163437595608381374685004929961773985) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-118014315486585973449004625340485234182661786947308893554549 / 3113954967356837765563723091445688296778514777216028912956750) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (467783212967140120539199519493980786181652900074056200051533813721 / 10960433482437442807568088280935596063207672186848608878616946280396) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (156275628963930179784041114100267710074622621883117648928990775979651009 / 2687726877053974049021747629665232012246096100111258808563646903703371940) := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (-340321 / 1938280) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (-337758662697 / 320501056643) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (-4032914975592981655 / 90062939930400614743) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-428403108754063448549742555050 / 244380308635831600367780529099) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (-626099303969538322611618922936264195 / 913604039126747975833717999405996609) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (-712176459959145197636960311815045272586250 / 30280071639901015991910286339751330999268063) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (1486621900998376998422461082559240030465556506937 / 2117578418017422524996152247070827965875293697083) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (1864689567975535932238598179032455292266748049776115910 / 3711006391853556277232687519121676274937000985992354797) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (8190035633460659160534509986277424361378056169970314737557 / 62279099347136755311274461828913765935570295544320578259135) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-2576592796629277884027143485143871416488931760000739673137378722725 / 2740108370609360701892022070233899015801918046712152219654236570099) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-239113486223082761614357909696890986171196635706378728249486644273367831 / 403159031558096107353262144449784801836914415016688821284547035555505791) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-5902813804013250767149763919481306062139587319996085287322529478530495774140 / 118220196282403926174578222805396660447573453073593881880763317675627800542923) := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- The exact candidate LDL factor entry at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (-83613429 / 193828000) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (-31221959989093 / 32050105664300) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (322436801984032581161 / 1801258798608012294860) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (488016664861062632271997025651 / 488760617271663200735561058198) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-67257958068990886459880949174485258533 / 91360403912674797583371799940599660900) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (16111375557525041813319409591876797086072629 / 60560143279802031983820572679502661998536126) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (295982379352985877756616030316024303493216258191239 / 847031367206969009998460898828331186350117478833200) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (-466834806817591800082378826232200899336843288518689517 / 2650718851323968769451919656515483053526429275708824855) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (127970703153874739791503318767513381718764181374777485429127 / 316673386510864857514954890655493725096120146835528364029500) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-13653968514120147357302992259018872747795993019340723535137558572449 / 21920866964874885615136176561871192126415344373697217757233892560792) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (-5840194050875908652586890268648935595290442630752203535825749954377175991 / 16126361262323844294130485777991392073476576600667552851381881422220231640) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (1019497378955020506570288363491070659154238173727291931843547612984965722837 / 118220196282403926174578222805396660447573453073593881880763317675627800542923) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (4825781675757007397948078160653829426932032143714988675827863885464356583794633427 / 17838746982784179023081422322948378011514892873221338964730072000104405512485333040) := rfl

/-- The exact candidate LDL factor entry at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- The exact candidate LDL pivot at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (48457 / 5000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (320501056643 / 387656000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (90062939930400614743 / 16025052832150000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (244380308635831600367780529099 / 450314699652003073715000000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (913604039126747975833717999405996609 / 97752123454332640147112211639600000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (30280071639901015991910286339751330999268063 / 456802019563373987916858999702998304500000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(3, 0)`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (2117578418017422524996152247070827965875293697083 / 1514003581995050799595514316987566549963403150000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(3, 1)`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (3711006391853556277232687519121676274937000985992354797 / 84703136720696900999846089882833118635011747883320000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(4, 0)`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (37367459608282053186764677097348259561342177326592346955481 / 296880511348284502178615001529734101994960078879388383760000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(4, 1)`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (2740108370609360701892022070233899015801918046712152219654236570099 / 93418649020705132966911692743370648903355443316480867388702500000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(5, 0)`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (403159031558096107353262144449784801836914415016688821284547035555505791 / 2192086696487488561513617656187119212641534437369721775723389256079200000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(5, 1)`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (118220196282403926174578222805396660447573453073593881880763317675627800542923 / 5375453754107948098043495259330464024492192200222517617127293807406743880000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(6, 0)`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (222984337284802237788517779036854725143936160915266737059125900001305068906066663 / 5911009814120196308728911140269833022378672653679694094038165883781390027146150000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(6, 1)`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (1788953523361590085781354766924581305985458452790668246437172579395731820353145380466273 / 71354987931136716092325689291793512046059571492885355858920288000417622049941332160000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Descent

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (9177683 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (30078329 / 60000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-1638793 / 500000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-76579589 / 75000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-20991371 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (789992021 / 1500000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (4186237 / 800000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (19934297 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (-41558817 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-723530193 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (7184263 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (52016533 / 31250000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (-2531581 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (3130629 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK0_14 : candidateK (0, 0) (7, 0) = (-14438377 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK0_15 : candidateK (0, 0) (7, 1) = (-7674837 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK0_16 : candidateK (0, 0) (8, 0) = (2596341 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK0_17 : candidateK (0, 0) (8, 1) = (-24718453 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (30078329 / 60000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (160215273 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (-486490757 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-77551087 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (-4731163 / 12000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-2464639 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (2020820139 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (87875689 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (-20724103 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-99155713 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (8014933 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (585318937 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (118271 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (24641457 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK1_14 : candidateK (0, 1) (7, 0) = (-29303481 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK1_15 : candidateK (0, 1) (7, 1) = (34092427 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK1_16 : candidateK (0, 1) (8, 0) = (-7745859 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK1_17 : candidateK (0, 1) (8, 1) = (-113038573 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-1638793 / 500000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (-486490757 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (106579047 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (353019351 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-3645547 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-508237667 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-323197091 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (4353293 / 7812500000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (100337397 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (64684911 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (-2801751 / 4000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-103318071 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (40168437 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (2142083 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK2_14 : candidateK (1, 0) (7, 0) = (-3126711 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK2_15 : candidateK (1, 0) (7, 1) = (-10258293 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK2_16 : candidateK (1, 0) (8, 0) = (5052613 / 4000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK2_17 : candidateK (1, 0) (8, 1) = (31750081 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-76579589 / 75000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-77551087 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (353019351 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (722344921 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (-580744139 / 375000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-3118601 / 7812500000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-1245269191 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-228199803 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (1459960829 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (434951 / 400000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (-153170061 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-20319797 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (118622537 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (228280233 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK3_14 : candidateK (1, 1) (7, 0) = (23829057 / 31250000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK3_15 : candidateK (1, 1) (7, 1) = (-5497253 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK3_16 : candidateK (1, 1) (8, 0) = (405227427 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK3_17 : candidateK (1, 1) (8, 1) = (45271837 / 50000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-20991371 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (-4731163 / 12000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-3645547 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (-580744139 / 375000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (67886217 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (703250681 / 300000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-97407771 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-900115213 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-132626917 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (279669641 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (57363421 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (5220089 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (-36401319 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-40776583 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK4_14 : candidateK (2, 0) (7, 0) = (19273403 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK4_15 : candidateK (2, 0) (7, 1) = (3987261 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK4_16 : candidateK (2, 0) (8, 0) = (-28141411 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK4_17 : candidateK (2, 0) (8, 1) = (-30500963 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (789992021 / 1500000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-2464639 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-508237667 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-3118601 / 7812500000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (703250681 / 300000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (716899603 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-37795499 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-249758189 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-758293 / 250000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (-1712479 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (9988391 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (1851903 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (-1721729 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (-9333933 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK5_14 : candidateK (2, 1) (7, 0) = (-846131 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK5_15 : candidateK (2, 1) (7, 1) = (8201799 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK5_16 : candidateK (2, 1) (8, 0) = (-216261 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK5_17 : candidateK (2, 1) (8, 1) = (-436073 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (4186237 / 800000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (2020820139 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-323197091 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-1245269191 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-97407771 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-37795499 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (82850627 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (1595222843 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-354959661 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-3945616407 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-73920867 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (618332979 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (354953 / 40000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (6894833 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK6_14 : candidateK (3, 0) (7, 0) = (-10816011 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK6_15 : candidateK (3, 0) (7, 1) = (-10065821 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK6_16 : candidateK (3, 0) (8, 0) = (-6136147 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK6_17 : candidateK (3, 0) (8, 1) = (-1301519 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (19934297 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (87875689 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (4353293 / 7812500000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-228199803 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-900115213 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-249758189 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (1595222843 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (520991469 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-15298693 / 4000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-132974287 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-1025087 / 1000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-286833 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (15623841 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (892851 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK7_14 : candidateK (3, 1) (7, 0) = (-401709279 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK7_15 : candidateK (3, 1) (7, 1) = (-1968693 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK7_16 : candidateK (3, 1) (8, 0) = (149869 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK7_17 : candidateK (3, 1) (8, 1) = (17539569 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (-41558817 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (-20724103 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (100337397 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (1459960829 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-132626917 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-758293 / 250000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-354959661 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-15298693 / 4000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (122558029 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (146882979 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-51461671 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-124359479 / 12500000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-118903137 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (451990619 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK8_14 : candidateK (4, 0) (7, 0) = (44383001 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK8_15 : candidateK (4, 0) (7, 1) = (1477499 / 1000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK8_16 : candidateK (4, 0) (8, 0) = (161077 / 80000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK8_17 : candidateK (4, 0) (8, 1) = (-17267 / 3125000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-723530193 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-99155713 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (64684911 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (434951 / 400000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (279669641 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (-1712479 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-3945616407 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-132974287 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (146882979 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (567232603 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (-28518929 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-592954781 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-66965541 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-1213993 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK9_14 : candidateK (4, 1) (7, 0) = (106364901 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK9_15 : candidateK (4, 1) (7, 1) = (555111 / 1250000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK9_16 : candidateK (4, 1) (8, 0) = (-10199761 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK9_17 : candidateK (4, 1) (8, 1) = (-4174011 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (7184263 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (8014933 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (-2801751 / 4000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (-153170061 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (57363421 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (9988391 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-73920867 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-1025087 / 1000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-51461671 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (-28518929 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (254495849 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (51977781 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (4783079 / 1000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-1858963859 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK10_14 : candidateK (5, 0) (7, 0) = (-167163191 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK10_15 : candidateK (5, 0) (7, 1) = (3845579287 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK10_16 : candidateK (5, 0) (8, 0) = (13057689 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK10_17 : candidateK (5, 0) (8, 1) = (29970653 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (52016533 / 31250000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (585318937 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-103318071 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-20319797 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (5220089 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (1851903 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (618332979 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-286833 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-124359479 / 12500000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-592954781 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (51977781 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (2557290657 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (2280301 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-97092041 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK11_14 : candidateK (5, 1) (7, 0) = (-23064697 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK11_15 : candidateK (5, 1) (7, 1) = (-12710103 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK11_16 : candidateK (5, 1) (8, 0) = (-4732193 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK11_17 : candidateK (5, 1) (8, 1) = (-8384667 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (-2531581 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (118271 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (40168437 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (118622537 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (-36401319 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (-1721729 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (354953 / 40000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (15623841 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-118903137 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-66965541 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (4783079 / 1000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (2280301 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (76707903 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (-42746263 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK12_14 : candidateK (6, 0) (7, 0) = (-525525547 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK12_15 : candidateK (6, 0) (7, 1) = (-1273043483 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK12_16 : candidateK (6, 0) (8, 0) = (25440649 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK12_17 : candidateK (6, 0) (8, 1) = (6820855629 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (3130629 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (24641457 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (2142083 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (228280233 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-40776583 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (-9333933 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (6894833 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (892851 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (451990619 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-1213993 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-1858963859 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-97092041 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (-42746263 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (1630328721 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK13_14 : candidateK (6, 1) (7, 0) = (56736899 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK13_15 : candidateK (6, 1) (7, 1) = (-656519229 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK13_16 : candidateK (6, 1) (8, 0) = (-3816111 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK13_17 : candidateK (6, 1) (8, 1) = (-897981 / 500000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK14_0 : candidateK (7, 0) (0, 0) = (-14438377 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK14_1 : candidateK (7, 0) (0, 1) = (-29303481 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK14_2 : candidateK (7, 0) (1, 0) = (-3126711 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK14_3 : candidateK (7, 0) (1, 1) = (23829057 / 31250000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK14_4 : candidateK (7, 0) (2, 0) = (19273403 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK14_5 : candidateK (7, 0) (2, 1) = (-846131 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK14_6 : candidateK (7, 0) (3, 0) = (-10816011 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK14_7 : candidateK (7, 0) (3, 1) = (-401709279 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK14_8 : candidateK (7, 0) (4, 0) = (44383001 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK14_9 : candidateK (7, 0) (4, 1) = (106364901 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK14_10 : candidateK (7, 0) (5, 0) = (-167163191 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK14_11 : candidateK (7, 0) (5, 1) = (-23064697 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK14_12 : candidateK (7, 0) (6, 0) = (-525525547 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK14_13 : candidateK (7, 0) (6, 1) = (56736899 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK14_14 : candidateK (7, 0) (7, 0) = (59469337 / 1250000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK14_15 : candidateK (7, 0) (7, 1) = (19317647 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK14_16 : candidateK (7, 0) (8, 0) = (-116448353 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK14_17 : candidateK (7, 0) (8, 1) = (-815225399 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK15_0 : candidateK (7, 1) (0, 0) = (-7674837 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK15_1 : candidateK (7, 1) (0, 1) = (34092427 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK15_2 : candidateK (7, 1) (1, 0) = (-10258293 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK15_3 : candidateK (7, 1) (1, 1) = (-5497253 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK15_4 : candidateK (7, 1) (2, 0) = (3987261 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK15_5 : candidateK (7, 1) (2, 1) = (8201799 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK15_6 : candidateK (7, 1) (3, 0) = (-10065821 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK15_7 : candidateK (7, 1) (3, 1) = (-1968693 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK15_8 : candidateK (7, 1) (4, 0) = (1477499 / 1000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK15_9 : candidateK (7, 1) (4, 1) = (555111 / 1250000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK15_10 : candidateK (7, 1) (5, 0) = (3845579287 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK15_11 : candidateK (7, 1) (5, 1) = (-12710103 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK15_12 : candidateK (7, 1) (6, 0) = (-1273043483 / 250000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK15_13 : candidateK (7, 1) (6, 1) = (-656519229 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK15_14 : candidateK (7, 1) (7, 0) = (19317647 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK15_15 : candidateK (7, 1) (7, 1) = (341356021 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK15_16 : candidateK (7, 1) (8, 0) = (-11445547 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK15_17 : candidateK (7, 1) (8, 1) = (-493049427 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK16_0 : candidateK (8, 0) (0, 0) = (2596341 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK16_1 : candidateK (8, 0) (0, 1) = (-7745859 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK16_2 : candidateK (8, 0) (1, 0) = (5052613 / 4000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK16_3 : candidateK (8, 0) (1, 1) = (405227427 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK16_4 : candidateK (8, 0) (2, 0) = (-28141411 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK16_5 : candidateK (8, 0) (2, 1) = (-216261 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK16_6 : candidateK (8, 0) (3, 0) = (-6136147 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK16_7 : candidateK (8, 0) (3, 1) = (149869 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK16_8 : candidateK (8, 0) (4, 0) = (161077 / 80000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK16_9 : candidateK (8, 0) (4, 1) = (-10199761 / 100000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK16_10 : candidateK (8, 0) (5, 0) = (13057689 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK16_11 : candidateK (8, 0) (5, 1) = (-4732193 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK16_12 : candidateK (8, 0) (6, 0) = (25440649 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK16_13 : candidateK (8, 0) (6, 1) = (-3816111 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK16_14 : candidateK (8, 0) (7, 0) = (-116448353 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK16_15 : candidateK (8, 0) (7, 1) = (-11445547 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK16_16 : candidateK (8, 0) (8, 0) = (31156923 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK16_17 : candidateK (8, 0) (8, 1) = (7798469 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK17_0 : candidateK (8, 1) (0, 0) = (-24718453 / 125000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK17_1 : candidateK (8, 1) (0, 1) = (-113038573 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK17_2 : candidateK (8, 1) (1, 0) = (31750081 / 20000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK17_3 : candidateK (8, 1) (1, 1) = (45271837 / 50000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK17_4 : candidateK (8, 1) (2, 0) = (-30500963 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK17_5 : candidateK (8, 1) (2, 1) = (-436073 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK17_6 : candidateK (8, 1) (3, 0) = (-1301519 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK17_7 : candidateK (8, 1) (3, 1) = (17539569 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK17_8 : candidateK (8, 1) (4, 0) = (-17267 / 3125000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK17_9 : candidateK (8, 1) (4, 1) = (-4174011 / 2000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK17_10 : candidateK (8, 1) (5, 0) = (29970653 / 5000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK17_11 : candidateK (8, 1) (5, 1) = (-8384667 / 10000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK17_12 : candidateK (8, 1) (6, 0) = (6820855629 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK17_13 : candidateK (8, 1) (6, 1) = (-897981 / 500000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK17_14 : candidateK (8, 1) (7, 0) = (-815225399 / 62500000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK17_15 : candidateK (8, 1) (7, 1) = (-493049427 / 500000000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK17_16 : candidateK (8, 1) (8, 0) = (7798469 / 2500000000) := rfl

/-- The exact rational descent matrix entry at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK17_17 : candidateK (8, 1) (8, 1) = (217983863 / 31250000000) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL0_14 : candidateL (0, 0) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL0_15 : candidateL (0, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL0_16 : candidateL (0, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL0_17 : candidateL (0, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (30078329 / 110132196) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL1_14 : candidateL (0, 1) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL1_15 : candidateL (0, 1) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL1_16 : candidateL (0, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL1_17 : candidateL (0, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-16387930 / 9177683) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-173593307361983232 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL2_14 : candidateL (1, 0) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL2_15 : candidateL (1, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL2_16 : candidateL (1, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL2_17 : candidateL (1, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-76579589 / 137665245) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-56422736709429004 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (6009503443608441910599718 / 54409524222763450190257401) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL3_14 : candidateL (1, 1) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL3_15 : candidateL (1, 1) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL3_16 : candidateL (1, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL3_17 : candidateL (1, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-20991371 / 36710732) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-17777769120564075 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-81613693260735207349910900 / 54409524222763450190257401) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-48215732902207345805185541173436332 / 16685510105108078704883817990595289) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL4_14 : candidateL (2, 0) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL4_15 : candidateL (2, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL4_16 : candidateL (2, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL4_17 : candidateL (2, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (789992021 / 2753304900) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-64477055727599509 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-37042622249536506469365407 / 108819048445526900380514802) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-37059174882924072046589001365500678 / 83427550525540393524419089952976445) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (4586987387762955948551134079506219875245681 / 20343225784620050616680931177762182971870470) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL5_14 : candidateL (2, 1) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL5_15 : candidateL (2, 1) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL5_16 : candidateL (2, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL5_17 : candidateL (2, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (104655925 / 36710732) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (431581428091086357 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-56965503094371939562946827 / 108819048445526900380514802) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (-4038868264820165811147216059375128 / 16685510105108078704883817990595289) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-31720274379140121075932780612951855865408571 / 16274580627696040493344744942209746377496376) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-53011515886086896372627574863703113137566386525679850 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL6_14 : candidateL (3, 0) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL6_15 : candidateL (3, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL6_16 : candidateL (3, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL6_17 : candidateL (3, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (19934297 / 229442075) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (21838743691152576 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (23261234089502902618285700 / 54409524222763450190257401) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-54618385028046913939522816110054667 / 83427550525540393524419089952976445) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-6072887073164581625721817610065984591862878 / 10171612892310025308340465588881091485935235) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (1109066522627992118959743433069470274003798770460928 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (1972376260319810609602533931498063568253188021703132068522672 / 15040227198782874670729969925523496963196867088179316878334155) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL7_14 : candidateL (3, 1) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL7_15 : candidateL (3, 1) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL7_16 : candidateL (3, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL7_17 : candidateL (3, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (-41558817 / 36710732) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (-248607163234768725 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (22098689451450747312237150 / 18136508074254483396752467) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (12872479586124431761510928595186114 / 2383644300729725529269116855799327) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-3529778610651120428294775628889332669376089 / 16274580627696040493344744942209746377496376) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (-48390158098598537275024624847394534288079864013078275 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-16918928368091320817753639129995408682910046761157778280185669 / 9024136319269724802437981955314098177918120252907590127000493) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-3088806479037030960720828725150006111750908847473095353646710616115332 / 837186258573068209739320970847777048326786014301113067282086915733171) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL8_14 : candidateL (4, 0) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL8_15 : candidateL (4, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL8_16 : candidateL (4, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL8_17 : candidateL (4, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-723530193 / 917768300) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (-98515808720073729 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (-8230150870909690327411107 / 36273016148508966793504934) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (-7649904608073057082966367251491288 / 83427550525540393524419089952976445) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (32940412680457536539923572773519298215883979 / 81372903138480202466723724711048731887481880) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-40387013729465208153068325214411863353141227059907468 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-7873204830582099350352673432696548071583177653357884137089783 / 15040227198782874670729969925523496963196867088179316878334155) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-233108378168910726508306904405470135527121040338173796029053842152876 / 837186258573068209739320970847777048326786014301113067282086915733171) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (651151427781354126889021095548848670463317456088577442864492838167547351496344 / 2807096957644339121911305229806056327727122759869930773907397930054290863245363) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL9_14 : candidateL (4, 1) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL9_15 : candidateL (4, 1) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL9_16 : candidateL (4, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL9_17 : candidateL (4, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (7184263 / 36710732) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (116198528852190675 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (19531710109787791852766275 / 36273016148508966793504934) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (-19160378141780837379545553551663154 / 16685510105108078704883817990595289) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (51459962903975355850367768716703768259635047 / 16274580627696040493344744942209746377496376) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (163384774589260816782432349474533771409345659308776000 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (566762118281008530999735149777502413689823661074789924446405 / 3008045439756574934145993985104699392639373417635863375666831) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (1753470730790992051464756628409462862778118811164497374158337050858771 / 837186258573068209739320970847777048326786014301113067282086915733171) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-3527257841304727903174411116908650184328426845810403929722636611366102332060289 / 2807096957644339121911305229806056327727122759869930773907397930054290863245363) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (-50585047627372774968877880511371895762731734290264590415592403039874491453966969884265 / 34940678843562154685990685546797005780528473780593445660598596310313451760699376939066) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL10_14 : candidateL (5, 0) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL10_15 : candidateL (5, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL10_16 : candidateL (5, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL10_17 : candidateL (5, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (208066132 / 229442075) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (118288000811945820 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-9721249274639140515231035 / 36273016148508966793504934) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-73912259656387477406361955560278892 / 83427550525540393524419089952976445) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (2167681251334335738698311360291331017193951 / 7397536648952745678793065882822611989771080) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (-8209040133438520840673998437516503807355438371894722 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (31330295180124828146584932589940133271472180003611528657206637 / 45120681596348624012189909776570490889590601264537950635002465) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-607521954966886908651539289284890273486790697398898694601211436524758 / 837186258573068209739320970847777048326786014301113067282086915733171) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-857767273333904496343952070476462075373033099984958440894200524241170949240423 / 2807096957644339121911305229806056327727122759869930773907397930054290863245363) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (-7374004755743942077372573917596856942912659759375991371896503181603063209587296065741 / 34940678843562154685990685546797005780528473780593445660598596310313451760699376939066) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (57216077147130641621614327898306554497230473247031788320282814257334748420112095471552191671 / 340414852879866230859199563418936439416280457966359491234676846103035367365139662590108249725) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL11_14 : candidateL (5, 1) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL11_15 : candidateL (5, 1) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL11_16 : candidateL (5, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL11_17 : candidateL (5, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (-5063162 / 9177683) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (46664344096373100 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (10950957074360604909226225 / 36273016148508966793504934) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-861938481489921227579501316638679 / 2383644300729725529269116855799327) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (-30166277407156554731583777079899223878073171 / 16274580627696040493344744942209746377496376) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (40995679689912790596264392659772849220039755325299150 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (6754391947884179784745695974045535262650937414702565312110439 / 3008045439756574934145993985104699392639373417635863375666831) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (4315633614103737859034205729778900104899914510931845586205184527500347 / 837186258573068209739320970847777048326786014301113067282086915733171) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (-2710000958976029923214737745243434056245500663914733848062022719505572270480373 / 2807096957644339121911305229806056327727122759869930773907397930054290863245363) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (16725108500492007580099162197685218203053533149434710388035559248694191270128973127135 / 34940678843562154685990685546797005780528473780593445660598596310313451760699376939066) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-36863141263222264543368070265006355347362830486982727712402801125876340149698985433935047897 / 68082970575973246171839912683787287883256091593271898246935369220607073473027932518021649945) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-509373856506576387356159610415778758122505606716477435527590594591279526025273205405195710798702965 / 650315414074966634302435629973736389475346566471661494543249088975427525480478044530589990639858714) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL12_14 : candidateL (6, 0) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL12_15 : candidateL (6, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL12_16 : candidateL (6, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL12_17 : candidateL (6, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (3130629 / 229442075) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (7011484247681424 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (20605888154613271655612008 / 54409524222763450190257401) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (53036564480849395249997006181310681 / 83427550525540393524419089952976445) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-60172081107730145351972938603106424899529973 / 81372903138480202466723724711048731887481880) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (-3673669361104250894773044842229843655387418603064209 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (3193456310716771808677021063046241636100956035984878171075057 / 75201135993914373353649849627617484815984335440896584391670775) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (-6572875115759824219936713406880751199037903416546425658386759161148887 / 4185931292865341048696604854238885241633930071505565336410434578665855) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (520360117025166662784084447475955941126557024766734860933258441633211701254044 / 2005069255460242229936646592718611662662230542764236267076712807181636330889545) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-72881971652701181810651484726741155497915849825574841290400096400257977735444633962243 / 87351697108905386714976713866992514451321184451483614151496490775783629401748442347665) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (-115312881484620229361955582543234982989354427545828483190223532643079324469691759009783143554 / 1702074264399331154295997817094682197081402289831797456173384230515176836825698312950541248625) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (817107526762988758065571482653516250788241317935821446605304407275361903421503907087541541750602379 / 3251577070374833171512178149868681947376732832358307472716245444877137627402390222652949953199293570) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (-2312824724136610555021080701455451903421707324421979454679099550668102445036931061001504249888328516577149 / 15132198566675576912028895745005064179025984457030734921425537015160475553213277308807730287733523835566425) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL13_14 : candidateL (6, 1) (7, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL13_15 : candidateL (6, 1) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL13_16 : candidateL (6, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL13_17 : candidateL (6, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL14_0 : candidateL (7, 0) (0, 0) = (-14438377 / 18355366) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL14_1 : candidateL (7, 0) (0, 1) = (-176901915428265750 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL14_2 : candidateL (7, 0) (1, 0) = (-35546460294981025033091025 / 18136508074254483396752467) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL14_3 : candidateL (7, 0) (1, 1) = (-5454022251566903102791032774064608 / 16685510105108078704883817990595289) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL14_4 : candidateL (7, 0) (2, 0) = (-13429774403183829224627102315718625536043631 / 16274580627696040493344744942209746377496376) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL14_5 : candidateL (7, 0) (2, 1) = (-104489883952330984948208469402903572625353740189015625 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL14_6 : candidateL (7, 0) (3, 0) = (-19387959658168681513504847085161417270255313309201512642422019 / 9024136319269724802437981955314098177918120252907590127000493) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL14_7 : candidateL (7, 0) (3, 1) = (-2603932442429014291224087647383192833249343286512972583322610249514963 / 837186258573068209739320970847777048326786014301113067282086915733171) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL14_8 : candidateL (7, 0) (4, 0) = (4903065388966336082046998492334233895082439702622105062215656746523421793742392 / 2807096957644339121911305229806056327727122759869930773907397930054290863245363) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL14_9 : candidateL (7, 0) (4, 1) = (13009686929609662675966635631901710756790575128989139840806626880041568869356143875845 / 17470339421781077342995342773398502890264236890296722830299298155156725880349688469533) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL14_10 : candidateL (7, 0) (5, 0) = (-2883639580346053406278498821069145222409952738456690804320232033638858050826741688085108942 / 4538864705064883078122660845585819192217072772884793216462357948040471564868528834534776663) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL14_11 : candidateL (7, 0) (5, 1) = (-593686850138686782749715692088545863637875354761377806335561133192909660884726028007844749368462875 / 650315414074966634302435629973736389475346566471661494543249088975427525480478044530589990639858714) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL14_12 : candidateL (7, 0) (6, 0) = (-293299416729931535728811555582253358331363308117268531757919143106390637844608253182743368919615749083545 / 605287942667023076481155829800202567161039378281229396857021480606419022128531092352309211509340953422657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL14_13 : candidateL (7, 0) (6, 1) = (10377356972404281933256192037449642262723701695396706202449913728737187709906055288340786426691426224535931086275 / 63512916603723647423244634793380985463962285294764999894250302279109265868112665060687728771519386157863002914701) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL14_14 : candidateL (7, 0) (7, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL14_15 : candidateL (7, 0) (7, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL14_16 : candidateL (7, 0) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL14_17 : candidateL (7, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL15_0 : candidateL (7, 1) (0, 0) = (-15349674 / 229442075) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL15_1 : candidateL (7, 1) (0, 1) = (28068353650255104 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL15_2 : candidateL (7, 1) (1, 0) = (-476678707793885583277203 / 3297546922591724253954994) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL15_3 : candidateL (7, 1) (1, 1) = (10553806222696632186113504470341069 / 83427550525540393524419089952976445) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL15_4 : candidateL (7, 1) (2, 0) = (25410530503844513691213608660830272466412399 / 40686451569240101233361862355524365943740940) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL15_5 : candidateL (7, 1) (2, 1) = (31436451423289047844054810430202645701415859339114529 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL15_6 : candidateL (7, 1) (3, 0) = (-182246320082551376041206310655384893961410251039792791613364726 / 225603407981743120060949548882852454447953006322689753175012325) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL15_7 : candidateL (7, 1) (3, 1) = (1120059454380597859118546615050883732981676607614334777095085706621827 / 4185931292865341048696604854238885241633930071505565336410434578665855) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL15_8 : candidateL (7, 1) (4, 0) = (1972770827889174970964027205691265002553278806616578579605763521771189942262887 / 14035484788221695609556526149030281638635613799349653869536989650271454316226815) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL15_9 : candidateL (7, 1) (4, 1) = (-49134632499066697344205885146530418726927449548381008381342159244637218541854080503129 / 174703394217810773429953427733985028902642368902967228302992981551567258803496884695330) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL15_10 : candidateL (7, 1) (5, 0) = (306887482785066706007852624054916045129304516592628394414507389591387540792477712117145877319 / 1702074264399331154295997817094682197081402289831797456173384230515176836825698312950541248625) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL15_11 : candidateL (7, 1) (5, 1) = (-1057219723219764480577513404300176626592207085291257684506032157280939537802756722583399821451221047 / 1625788535187416585756089074934340973688366416179153736358122722438568813701195111326474976599646785) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL15_12 : candidateL (7, 1) (6, 0) = (-2149826936021056788393760630040589905316992260363465774263486786889402247876475769256059694875743933602642 / 15132198566675576912028895745005064179025984457030734921425537015160475553213277308807730287733523835566425) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL15_13 : candidateL (7, 1) (6, 1) = (-2601848818711421862820624671278488337224543436414066986886990126521661319511308410186361965248287402530126661927 / 63512916603723647423244634793380985463962285294764999894250302279109265868112665060687728771519386157863002914701) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL15_14 : candidateL (7, 1) (7, 0) = (10355414289312211226498562901885041842599745117768690878347879250265790742968329681712017201608907196277228332177532517 / 38134473909326224396418330191056592506120801854474170967941119568794971243517897398800653539851535665944138616070364100) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL15_15 : candidateL (7, 1) (7, 1) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL15_16 : candidateL (7, 1) (8, 0) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL15_17 : candidateL (7, 1) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL16_0 : candidateL (8, 0) (0, 0) = (2596341 / 9177683) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL16_1 : candidateL (8, 0) (0, 1) = (-87408214256484000 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL16_2 : candidateL (8, 0) (1, 0) = (45250887661672965975514375 / 108819048445526900380514802) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL16_3 : candidateL (8, 0) (1, 1) = (2412064197605685357232027447433071 / 2383644300729725529269116855799327) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL16_4 : candidateL (8, 0) (2, 0) = (2207688717406571091276204546848716816941093 / 5424860209232013497781581647403248792498792) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL16_5 : candidateL (8, 0) (2, 1) = (-9080196698264163542299238200652742490183927823724300 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL16_6 : candidateL (8, 0) (3, 0) = (828281493718753618181476325636204425007664856728945672344549 / 3008045439756574934145993985104699392639373417635863375666831) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL16_7 : candidateL (8, 0) (3, 1) = (737143684930307280542483654354055749053361987026429796188656153955337 / 837186258573068209739320970847777048326786014301113067282086915733171) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL16_8 : candidateL (8, 0) (4, 0) = (-997111890902345085604622774037448285120746953998623404754431607111868677655383 / 2807096957644339121911305229806056327727122759869930773907397930054290863245363) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL16_9 : candidateL (8, 0) (4, 1) = (16575223498486134984830089396176583914713755073365806813159806737211780502735706203485 / 17470339421781077342995342773398502890264236890296722830299298155156725880349688469533) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL16_10 : candidateL (8, 0) (5, 0) = (185904503290874403400212868539889997103077290538887527942440487897943729875425107458850500 / 4538864705064883078122660845585819192217072772884793216462357948040471564868528834534776663) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL16_11 : candidateL (8, 0) (5, 1) = (117198101545920859748797616013360625261274640890357635059591707153159820695683873507184710018069200 / 325157707037483317151217814986868194737673283235830747271624544487713762740239022265294995319929357) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL16_12 : candidateL (8, 0) (6, 0) = (172784215466788949591097780049164199434473553644037430815732580319211689265631840865344499305683025662704 / 605287942667023076481155829800202567161039378281229396857021480606419022128531092352309211509340953422657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL16_13 : candidateL (8, 0) (6, 1) = (-42299945177432331393876365226765633552984437852050313677596301424627683561871007546338111531615886548221282915775 / 63512916603723647423244634793380985463962285294764999894250302279109265868112665060687728771519386157863002914701) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL16_14 : candidateL (8, 0) (7, 0) = (-1532995886534485754392543884119585687931078415376947860465921718657583457013920756771428894695302408352382847211465159 / 3813447390932622439641833019105659250612080185447417096794111956879497124351789739880065353985153566594413861607036410) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL16_15 : candidateL (8, 0) (7, 1) = (-3992651400578136158106580270319608443487427819706157058697991652446066596878472581223570073807345936082831332863918911369170 / 19308944955006776823920840236468788102991929835784071577183073492912484922711227444940862754713504395377564516288549323091721) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL16_16 : candidateL (8, 0) (8, 0) = 1 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL16_17 : candidateL (8, 0) (8, 1) = 0 := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL17_0 : candidateL (8, 1) (0, 0) = (-24718453 / 229442075) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL17_1 : candidateL (8, 1) (0, 1) = (-28425681691128480 / 83251512203571023) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL17_2 : candidateL (8, 1) (1, 0) = (36447740003464486824466895 / 108819048445526900380514802) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL17_3 : candidateL (8, 1) (1, 1) = (79180310390073547312736797110434968 / 83427550525540393524419089952976445) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL17_4 : candidateL (8, 1) (2, 0) = (-2842321341416724326892103824606833631014473 / 27124301046160067488907908237016243962493960) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL17_5 : candidateL (8, 1) (2, 1) = (15672700131401296928243770892871186264563326401231438 / 23256266896900148784053068868894003458261516955329657) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL17_6 : candidateL (8, 1) (3, 0) = (158915431812676584976168882389656053997334764684690021528984753 / 225603407981743120060949548882852454447953006322689753175012325) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL17_7 : candidateL (8, 1) (3, 1) = (10996362599067121333782428533923159001808736071372614636303031049343294 / 4185931292865341048696604854238885241633930071505565336410434578665855) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL17_8 : candidateL (8, 1) (4, 0) = (-8029962289426975153692649028059270716710065812234415581262245071484274409689261 / 14035484788221695609556526149030281638635613799349653869536989650271454316226815) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL17_9 : candidateL (8, 1) (4, 1) = (150944669269924303798015117147663482510599375755574803753772889670023014826050886218417 / 174703394217810773429953427733985028902642368902967228302992981551567258803496884695330) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL17_10 : candidateL (8, 1) (5, 0) = (-158153451361737866864451152932362080453485553906894790030643886178478865901952301737208016001 / 1702074264399331154295997817094682197081402289831797456173384230515176836825698312950541248625) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL17_11 : candidateL (8, 1) (5, 1) = (-459647561831462848704958398984768254395193833869118313041843774052471592792541602841444692779419427 / 1625788535187416585756089074934340973688366416179153736358122722438568813701195111326474976599646785) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL17_12 : candidateL (8, 1) (6, 0) = (8212958291508864408092491737857605126743569577950593494083766215924205904092331866817467753450744225285864 / 15132198566675576912028895745005064179025984457030734921425537015160475553213277308807730287733523835566425) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL17_13 : candidateL (8, 1) (6, 1) = (-37267433460897474048893069293265700812266626013605973043367291754054036430453375572968357913482424543253592693660 / 63512916603723647423244634793380985463962285294764999894250302279109265868112665060687728771519386157863002914701) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL17_14 : candidateL (8, 1) (7, 0) = (-2547834753031825365480382737768899769589260257301071587901843691709539984096066552511811888297769965845660040595882667 / 11440342172797867318925499057316977751836240556342251290382335870638491373055369219640196061955460699783241584821109230) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL17_15 : candidateL (8, 1) (7, 1) = (-2652678675961115634636502197102176791050917423094972349167454664263505608093387853635678005868196118692271733229993890805938 / 96544724775033884119604201182343940514959649178920357885915367464562424613556137224704313773567521976887822581442746615458605) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL17_16 : candidateL (8, 1) (8, 0) = (31551381000688654565542354215008805845923720601061550892311027704263901411231349640435251429185027696584160453739511020050671614503 / 87152792053935708931004112548126178497600894316823608330757688413636303786026857707147518436474937964337396395267510312898785145175) := rfl

/-- The exact rational candidate LDL lower-factor entry at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL17_17 : candidateL (8, 1) (8, 1) = 1 := rfl

/-- The exact candidate LDL pivot at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (9177683 / 5000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (83251512203571023 / 165198294000000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (54409524222763450190257401 / 20812878050892755750000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (16685510105108078704883817990595289 / 27204762111381725095128700500000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (2034322578462005061668093117776218297187047 / 1042844381569254919055238624412205562500000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (23256266896900148784053068868894003458261516955329657 / 50858064461550126541702327944405457429676175000000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(3, 0)`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (9024136319269724802437981955314098177918120252907590127000493 / 3721002703504023805448491019023040553321842712852745120000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(3, 1)`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (837186258573068209739320970847777048326786014301113067282086915733171 / 1504022719878287467072996992552349696319686708817931687833415500000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(4, 0)`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (2807096957644339121911305229806056327727122759869930773907397930054290863245363 / 1255779387859602314608981456271665572490179021451669600923130373599756500000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(4, 1)`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (17470339421781077342995342773398502890264236890296722830299298155156725880349688469533 / 701774239411084780477826307451514081931780689967482693476849482513572715811340750000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(5, 0)`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (13616594115194649234367982536757457576651218318654379649387073844121414694605586503604329989 / 139762715374248618743962742187188023122113895122373782642394385241253807042797507756264000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(5, 1)`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (325157707037483317151217814986868194737673283235830747271624544487713762740239022265294995319929357 / 17020742643993311542959978170946821970814022898317974561733842305151768368256983129505412486250000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(6, 0)`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (605287942667023076481155829800202567161039378281229396857021480606419022128531092352309211509340953422657 / 13006308281499332686048712599474727789506931329433229890864981779508550509609560890611799812797174280000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(6, 1)`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (63512916603723647423244634793380985463962285294764999894250302279109265868112665060687728771519386157863002914701 / 7566099283337788456014447872502532089512992228515367460712768507580237776606638654403865143866761917783212500000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(7, 0)`. -/
@[simp] theorem lookupD14 : candidateD (7, 0) = (1144034217279786731892549905731697775183624055634225129038233587063849137305536921964019606195546069978324158482110923 / 63512916603723647423244634793380985463962285294764999894250302279109265868112665060687728771519386157863002914701000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(7, 1)`. -/
@[simp] theorem lookupD15 : candidateD (7, 1) = (19308944955006776823920840236468788102991929835784071577183073492912484922711227444940862754713504395377564516288549323091721 / 3813447390932622439641833019105659250612080185447417096794111956879497124351789739880065353985153566594413861607036410000000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(8, 0)`. -/
@[simp] theorem lookupD16 : candidateD (8, 0) = (3486111682157428357240164501925047139904035772672944333230307536545452151441074308285900737458997518573495855810700412515951405807 / 482723623875169420598021005911719702574798245894601789429576837322812123067780686123521568867837609884439112907213733077293025000000000) := rfl

/-- The exact candidate LDL pivot at coordinate `(8, 1)`. -/
@[simp] theorem lookupD17 : candidateD (8, 1) = (3172142240828041132963770761127283185229153587803186976525458252051737786444353341949158042738994072552730010930955112334316492957627346271 / 653645940404517816982530844110946338732006707376177062480682663102272278395201432803606388273562034732530472964506327346740888588812500000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Descent
