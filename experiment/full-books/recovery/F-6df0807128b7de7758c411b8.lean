import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section03
import ReasLib.Analysis.InnerProductSpace.EuclideanPlane
import ReasLib.Topology.Compact.RealValued
import ReasLib.Topology.UniformSpace.HeineCantor
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6df0807128b7de7758c411b8



section Chap02
section Section03

                                                                                                   
                                                                     

theorem recovered_0 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    IsCompact (f '' K) := by
  first
  | exact _root_.IsCompact.image
  | exact _root_.IsCompact.image (X := X) (Y := Y) (f := f) (hf := hf) (K := K) (hK := hK)
  | solve | apply _root_.IsCompact.image <;> assumption
  | solve | symm; apply _root_.IsCompact.image <;> assumption

#print axioms recovered_0
alias «continuous_maps_preserve_compactness» := recovered_0

lemma recovered_1 {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) : ∃ M : ℝ, ∀ x : X, |f x| ≤ M := by
  exact (Continuous.bounded_and_exists_extrema hf).1

#print axioms recovered_1
alias «helperForProposition_2_15_abs_bound» := recovered_1

lemma recovered_2 {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → ℝ} (hf : Continuous f) (hne : Nonempty X) :
    ∃ x_max x_min : X, (∀ x : X, f x ≤ f x_max) ∧ (∀ x : X, f x_min ≤ f x) := by
  exact (Continuous.bounded_and_exists_extrema hf).2 hne

#print axioms recovered_2
alias «helperForProposition_2_15_exists_argmax_argmin» := recovered_2

theorem recovered_3 {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧
      (Nonempty X → ∃ x_max x_min : X, (∀ x : X, f x ≤ f x_max) ∧
        (∀ x : X, f x_min ≤ f x)) := by
  first
  | exact _root_.Continuous.bounded_and_exists_extrema
  | exact _root_.Continuous.bounded_and_exists_extrema (X := X) (f := f) (hf := hf)
  | solve | apply _root_.Continuous.bounded_and_exists_extrema <;> assumption
  | solve | symm; apply _root_.Continuous.bounded_and_exists_extrema <;> assumption

#print axioms recovered_3
alias «maximum_principle» := recovered_3

abbrev recovered_4 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  UniformContinuous f

                                                                                          

theorem recovered_owner_equation_4 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : recovered_4 (X := X) (Y := Y) (f := f) = (_root_.UniformContinuous f) := by rfl
#print axioms recovered_owner_equation_4
#print axioms recovered_4
abbrev IsUniformlyContinuous {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  UniformContinuous f

                                                                                          

lemma recovered_5 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) : IsUniformlyContinuous f ↔ UniformContinuous f := Iff.rfl

/-  Theorem 2.7: Let `(X, d_X)` and `(Y, d_Y)` be metric spaces and assume `X` is compact. For a
function `f : X → Y`, `f` is continuous on `X` if and only if `f` is uniformly continuous on `X`. -/

#print axioms recovered_5
alias «isUniformlyContinuous_iff_uniformContinuous» := recovered_5

theorem recovered_6 {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] [CompactSpace X] {f : X → Y} :
    Continuous f ↔ IsUniformlyContinuous f := by
  constructor
  · intro hf
    have huc : UniformContinuous f :=
      CompactSpace.uniformContinuous_of_continuous (f := f) hf
    simpa [IsUniformlyContinuous] using huc
  · intro hf
    have huc : UniformContinuous f := by
      simpa [IsUniformlyContinuous] using hf
    exact huc.continuous

/-  Proposition 2.16: If `f : X → Y` and `g : Y → Z` are uniformly continuous between metric
spaces, then `g ∘ f : X → Z` is uniformly continuous. -/

#print axioms recovered_6
alias «continuous_iff_uniformlyContinuous_of_compact» := recovered_6

theorem recovered_7 {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {f : X → Y} {g : Y → Z} (hf : IsUniformlyContinuous f)
    (hg : IsUniformlyContinuous g) : IsUniformlyContinuous (g ∘ f) := by
  dsimp [IsUniformlyContinuous] at hf hg ⊢
  exact hg.comp hf

/-  Helper for Proposition 2.17: Euclidean distance in `ℝ²` is bounded by the sum of coordinate distances. -/

#print axioms recovered_7
alias «uniformlyContinuous_comp» := recovered_7

lemma recovered_8 (a b c d : ℝ) :
    dist (!₂[a,b] : EuclideanSpace ℝ (Fin 2)) !₂[c,d] ≤ dist a c + dist b d := by
  first
  | exact _root_.EuclideanSpace.dist_fin_two_le_add
  | exact _root_.EuclideanSpace.dist_fin_two_le_add (a := a) (b := b) (c := c) (d := d)
  | solve | apply _root_.EuclideanSpace.dist_fin_two_le_add <;> assumption
  | solve | symm; apply _root_.EuclideanSpace.dist_fin_two_le_add <;> assumption

#print axioms recovered_8
alias «helperForProposition_2_17_dist_finTwo_pair_le_add» := recovered_8

lemma recovered_9 {X : Type*} [MetricSpace X]
    {f g : X → ℝ} (x y : X) :
    dist (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2)) !₂[f y, g y]
      ≤ dist (f x) (f y) + dist (g x) (g y) := by
  simpa using
    (helperForProposition_2_17_dist_finTwo_pair_le_add (f x) (g x) (f y) (g y))

/-  Proposition 2.17: Let `(X, d_X)` be a metric space, and let `f, g : X → ℝ` be uniformly
continuous. Equip `ℝ²` with the standard metric
`d((a, b), (c, d)) = √((a - c)^2 + (b - d)^2)`. Define `(f, g) : X → ℝ²` by
`(f, g)(x) = (f x, g x)`. Then `(f, g)` is uniformly continuous. -/

#print axioms recovered_9
alias «helperForProposition_2_17_dist_pair_le_add_coords» := recovered_9

theorem recovered_10 {X : Type*} [MetricSpace X] {f g : X → ℝ}
    (hf : IsUniformlyContinuous f) (hg : IsUniformlyContinuous g) :
    IsUniformlyContinuous
      (fun x : X => !₂[f x, g x] : X → EuclideanSpace ℝ (Fin 2)) := by
  dsimp [IsUniformlyContinuous] at hf hg ⊢
  refine (Metric.uniformContinuous_iff).2 ?_
  intro ε hε
  have hf_eps := (Metric.uniformContinuous_iff).1 hf
  have hg_eps := (Metric.uniformContinuous_iff).1 hg
  have hε2 : 0 < ε / 2 := by
    linarith
  rcases hf_eps (ε / 2) hε2 with ⟨δf, hδf_pos, hδf⟩
  rcases hg_eps (ε / 2) hε2 with ⟨δg, hδg_pos, hδg⟩
  refine ⟨min δf δg, ?_, ?_⟩
  · exact (lt_min_iff).2 ⟨hδf_pos, hδg_pos⟩
  · intro x y hxy
    have hxy' : dist x y < δf ∧ dist x y < δg := (lt_min_iff).1 hxy
    have hfx : dist (f x) (f y) < ε / 2 := hδf hxy'.1
    have hgx : dist (g x) (g y) < ε / 2 := hδg hxy'.2
    have hdist_le :
        dist (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2)) !₂[f y, g y]
          ≤ dist (f x) (f y) + dist (g x) (g y) :=
      helperForProposition_2_17_dist_pair_le_add_coords x y
    have hsum_lt : dist (f x) (f y) + dist (g x) (g y) < ε := by
      have hsum : dist (f x) (f y) + dist (g x) (g y) < ε / 2 + ε / 2 :=
        add_lt_add hfx hgx
      simpa [add_halves] using hsum
    exact lt_of_le_of_lt hdist_le hsum_lt

/-  The map `a(x,y)=x+y` on `ℝ²`, viewed as `EuclideanSpace ℝ (Fin 2)`. -/

#print axioms recovered_10
alias «uniformlyContinuous_pair» := recovered_10

def recovered_11 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 + p 1

                                                                          

example : @recovered_11 = (by first | exact @_root_.EuclideanSpace.coordAdd | (apply _root_.EuclideanSpace.coordAdd <;> assumption) | (intros; apply _root_.EuclideanSpace.coordAdd <;> assumption)) := rfl
#print axioms recovered_11
abbrev coordAdd : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 + p 1

                                                                          

def recovered_12 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 - p 1

                                                                          

example : @recovered_12 = (by first | exact @_root_.EuclideanSpace.coordSub | (apply _root_.EuclideanSpace.coordSub <;> assumption) | (intros; apply _root_.EuclideanSpace.coordSub <;> assumption)) := rfl
#print axioms recovered_12
abbrev coordSub : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 - p 1

                                                                          

def recovered_13 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 * p 1

                                                                                                  

example : @recovered_13 = (by first | exact @_root_.EuclideanSpace.coordMul | (apply _root_.EuclideanSpace.coordMul <;> assumption) | (intros; apply _root_.EuclideanSpace.coordMul <;> assumption)) := rfl
#print axioms recovered_13
abbrev coordMul : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 * p 1

                                                                                                  

lemma recovered_14
    (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (p 0) (q 0) ≤ dist p q ∧ dist (p 1) (q 1) ≤ dist p q := by
  have hdist :
      dist p q = Real.sqrt (dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2) := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, pow_two]
  have hcoord0 : dist (p 0) (q 0) ≤ dist p q := by
    have hsq :
        dist (p 0) (q 0) ^ 2 ≤ dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2 := by
      nlinarith
    have hle :
        dist (p 0) (q 0) ≤
          Real.sqrt (dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    simpa [hdist] using hle
  have hcoord1 : dist (p 1) (q 1) ≤ dist p q := by
    have hsq :
        dist (p 1) (q 1) ^ 2 ≤ dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2 := by
      nlinarith
    have hle :
        dist (p 1) (q 1) ≤
          Real.sqrt (dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    simpa [hdist] using hle
  exact ⟨hcoord0, hcoord1⟩
#print axioms recovered_14
alias «helperForProposition_2_18_dist_coord0_coord1_le_dist» := recovered_14

lemma recovered_15 :
    IsUniformlyContinuous coordAdd := by
  dsimp [IsUniformlyContinuous, coordAdd]
  refine (Metric.uniformContinuous_iff).2 ?_
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  · linarith
  · intro p q hdist
    have hcoord := helperForProposition_2_18_dist_coord0_coord1_le_dist p q
    have hdist_le :
        dist (p 0 + p 1) (q 0 + q 1)
          ≤ dist (p 0) (q 0) + dist (p 1) (q 1) :=
      dist_add_add_le _ _ _ _
    have hsum_le :
        dist (p 0) (q 0) + dist (p 1) (q 1) ≤ dist p q + dist p q := by
      nlinarith [hcoord.1, hcoord.2]
    have hsum_lt : dist p q + dist p q < ε := by
      have hsum : dist p q + dist p q < ε / 2 + ε / 2 := add_lt_add hdist hdist
      simpa [add_halves] using hsum
    exact lt_of_le_of_lt (le_trans hdist_le hsum_le) hsum_lt

/-  Helper for Proposition 2.18: uniform continuity of `coordSub`. -/

#print axioms recovered_15
alias «helperForProposition_2_18_uniformlyContinuous_coordAdd» := recovered_15

lemma recovered_16 :
    IsUniformlyContinuous coordSub := by
  dsimp [IsUniformlyContinuous, coordSub]
  refine (Metric.uniformContinuous_iff).2 ?_
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  · linarith
  · intro p q hdist
    have hcoord := helperForProposition_2_18_dist_coord0_coord1_le_dist p q
    have hdist_le :
        dist (p 0 - p 1) (q 0 - q 1)
          ≤ dist (p 0) (q 0) + dist (p 1) (q 1) :=
      dist_sub_sub_le _ _ _ _
    have hsum_le :
        dist (p 0) (q 0) + dist (p 1) (q 1) ≤ dist p q + dist p q := by
      nlinarith [hcoord.1, hcoord.2]
    have hsum_lt : dist p q + dist p q < ε := by
      have hsum : dist p q + dist p q < ε / 2 + ε / 2 := add_lt_add hdist hdist
      simpa [add_halves] using hsum
    exact lt_of_le_of_lt (le_trans hdist_le hsum_le) hsum_lt

/-  Helper for Proposition 2.18: `coordMul` fails uniform continuity on `ℝ²`. -/

#print axioms recovered_16
alias «helperForProposition_2_18_uniformlyContinuous_coordSub» := recovered_16

lemma recovered_17 :
    ¬ IsUniformlyContinuous coordMul := by
  dsimp [IsUniformlyContinuous, coordMul]
  intro huc
  have huc' := (Metric.uniformContinuous_iff).1 huc
  have hε : 0 < (1 / 2 : ℝ) := by
    norm_num
  rcases huc' (1 / 2 : ℝ) hε with ⟨δ, hδpos, hδ⟩
  rcases exists_nat_one_div_lt hδpos with ⟨n, hn⟩
  let t : ℝ := (n : ℝ) + 1
  have htpos : 0 < t := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by
      nlinarith
    simpa [t] using hpos
  have ht_ne : t ≠ 0 := ne_of_gt htpos
  let p : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[t, 1 / t]
  have hdist_pq : dist p q < δ := by
    have hdist_eq : dist p q = |t|⁻¹ := by
      simp [p, q, EuclideanSpace.dist_eq, Fin.sum_univ_two, pow_two]
    have hdist_eq' : dist p q = t⁻¹ := by
      simpa [abs_of_pos htpos] using hdist_eq
    have hlt : t⁻¹ < δ := by
      simpa [t] using hn
    simpa [hdist_eq'] using hlt
  have hdist_mul_lt : dist (coordMul p) (coordMul q) < (1 / 2 : ℝ) := hδ hdist_pq
  have hdist_mul_eq : dist (coordMul p) (coordMul q) = (1 : ℝ) := by
    simp [coordMul, p, q, ht_ne]
  have hlt : (1 : ℝ) < (1 / 2 : ℝ) := by
    simpa [hdist_mul_eq] using hdist_mul_lt
  linarith

/-  Proposition 2.18: On `ℝ²` with the Euclidean metric and `ℝ` with the usual metric, the maps
`a(x,y)=x+y` and `s(x,y)=x-y` are uniformly continuous, whereas `m(x,y)=x*y` is not uniformly
continuous. -/

#print axioms recovered_17
alias «helperForProposition_2_18_not_uniformlyContinuous_coordMul» := recovered_17

lemma recovered_18 :
    IsUniformlyContinuous coordAdd ∧ IsUniformlyContinuous coordSub ∧
      ¬ IsUniformlyContinuous coordMul := by
  refine And.intro ?_ ?_
  · exact helperForProposition_2_18_uniformlyContinuous_coordAdd
  · refine And.intro ?_ ?_
    · exact helperForProposition_2_18_uniformlyContinuous_coordSub
    · exact helperForProposition_2_18_not_uniformlyContinuous_coordMul

/-  Proposition 2.19: Let `(X, d)` be a metric space and let `f, g : X → ℝ` be uniformly
continuous. Then the functions `f + g` and `f - g` are uniformly continuous on `X`. -/

#print axioms recovered_18
alias «uniformlyContinuous_add_sub_not_mul» := recovered_18

theorem recovered_19 {X : Type*} [MetricSpace X] {f g : X → ℝ}
    (hf : IsUniformlyContinuous f) (hg : IsUniformlyContinuous g) :
    IsUniformlyContinuous (f + g) ∧ IsUniformlyContinuous (f - g) := by
  have hpair :
      IsUniformlyContinuous
        (fun x : X => !₂[f x, g x] : X → EuclideanSpace ℝ (Fin 2)) :=
    uniformlyContinuous_pair hf hg
  have hadd :
      IsUniformlyContinuous
        (coordAdd ∘ (fun x : X => !₂[f x, g x] : X → EuclideanSpace ℝ (Fin 2))) :=
    uniformlyContinuous_comp hpair helperForProposition_2_18_uniformlyContinuous_coordAdd
  have hsub :
      IsUniformlyContinuous
        (coordSub ∘ (fun x : X => !₂[f x, g x] : X → EuclideanSpace ℝ (Fin 2))) :=
    uniformlyContinuous_comp hpair helperForProposition_2_18_uniformlyContinuous_coordSub
  refine And.intro ?_ ?_
  · simpa [Function.comp, coordAdd] using hadd
  · simpa [Function.comp, coordSub] using hsub


#print axioms recovered_19
alias «uniformlyContinuous_add_sub» := recovered_19
end Section03
end Chap02



end Recovery_F_6df0807128b7de7758c411b8
