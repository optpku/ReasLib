import ReasLib.Analysis.KurdykaLojasiewicz.Convergence
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.CompactSqrt
-- Two finite rays with an infinite gap. The two zero-level centres need
-- distinct neighbourhoods; the supplied local coefficients are 2 and 3.
def objective (x : ℝ) : EReal :=
  if x≤-1 then (( (x+1)^2/2 : ℝ):EReal)
  else if 1≤x then (((x-1)^2/2:ℝ):EReal) else ⊤
def slope (x : ℝ) : ENNReal :=
  if x≤-1 then ENNReal.ofReal |x+1|
  else if 1≤x then ENNReal.ofReal |x-1| else 0
def centres : Set ℝ := {-1,1}

private theorem basic_sqrt (v : ℝ) (hp : 0<v^2/2) :
    1 ≤ ENNReal.ofReal (2/(2*Real.sqrt (v^2/2)))*ENNReal.ofReal |v| := by
  have hs : 0<Real.sqrt (v^2/2) := Real.sqrt_pos.mpr hp
  have hle : Real.sqrt (v^2/2)≤|v| := by
    calc
      _ ≤ Real.sqrt (v^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])
      _ = _ := Real.sqrt_sq_eq_abs v
  rw [←ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal]
  have he : (2:ℝ)/(2*Real.sqrt (v^2/2))=1/Real.sqrt (v^2/2) := by ring
  rw [he,one_div,mul_comm,←div_eq_mul_inv]
  exact (one_le_div hs).mpr hle

private theorem finite_sqrt {y b : ℝ} (hb : objective y=(b:EReal)) (hp : 0<b) :
    1 ≤ ENNReal.ofReal (2/(2*Real.sqrt b))*slope y := by
  by_cases hl : y≤-1
  · have he : b=(y+1)^2/2 := (EReal.coe_injective (by simpa only [objective,if_pos hl] using hb)).symm
    subst b
    simpa only [slope,if_pos hl] using basic_sqrt (y+1) hp
  · by_cases hr : 1≤y
    · have he : b=(y-1)^2/2 := (EReal.coe_injective (by simpa only [objective,if_neg hl,if_pos hr] using hb)).symm
      subst b
      simpa only [slope,if_neg hl,if_pos hr] using basic_sqrt (y-1) hp
    · simp [objective,hl,hr] at hb

private theorem local_data (x : ℝ) (hx : x∈centres) :
    ∃ A>0, ∃ η>0, ∃ U∈𝓝 x,
      ∀ y∈U, ∀ b : ℝ, objective y=(b:EReal) → (0:ℝ)<b → b<0+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (b-0)))*slope y := by
  simp only [centres,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · refine ⟨2,by norm_num,1,by norm_num,Iio 0,Iio_mem_nhds (by norm_num),?_⟩
    intro y _ b hb hp _
    simpa only [sub_zero] using finite_sqrt hb hp
  · refine ⟨3,by norm_num,2,by norm_num,Ioi 0,Ioi_mem_nhds (by norm_num),?_⟩
    intro y _ b hb hp _
    have h := finite_sqrt hb hp
    have hcoef : (2:ℝ)/(2*Real.sqrt b)≤3/(2*Real.sqrt b) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    simpa only [sub_zero] using h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _)

private theorem level (x : ℝ) (hx : x∈centres) : objective x=(0:EReal) := by
  simp only [centres,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl <;> norm_num [objective]

theorem two_centre_uniform : ∃ ε>0, ∃ η>0, ∃ A>0,
    ∀ y∈Metric.thickening ε centres, ∀ b : ℝ, objective y=(b:EReal) →
      0<b → b<η → 1≤ENNReal.ofReal (A/(2*Real.sqrt b))*slope y := by
  have hc : IsCompact centres := ((Set.finite_singleton (1:ℝ)).insert (-1)).isCompact
  simpa only [sub_zero,zero_add] using hc.exists_uniform_sqrt_kl_inequality_ereal level local_data

-- The actual returned positive band contains finite positive-energy points.
-- This prevents the compact uniformization test from succeeding vacuously.
theorem nonempty_uniform_band : ∃ ε>0, ∃ η>0, ∃ A>0,
    (∀ y∈Metric.thickening ε centres, ∀ b : ℝ, objective y=(b:EReal) →
      0<b → b<η → 1≤ENNReal.ofReal (A/(2*Real.sqrt b))*slope y) ∧
    ∃ y∈Metric.thickening ε centres, ∃ b : ℝ, objective y=(b:EReal) ∧ 0<b ∧ b<η := by
  obtain ⟨ε,hε,η,hη,A,hA,hh⟩ := two_centre_uniform
  let a := min (ε/2) (Real.sqrt η/2)
  have ha : 0<a := lt_min (by linarith) (by positivity)
  have hbound : a≤Real.sqrt η/2 := min_le_right _ _
  have haε : a<ε := (min_le_left _ _).trans_lt (by linarith)
  have hs : (Real.sqrt η)^2=η := Real.sq_sqrt hη.le
  have hsq : a^2≤(Real.sqrt η/2)^2 := pow_le_pow_left₀ ha.le hbound 2
  refine ⟨ε,hε,η,hη,A,hA,hh,1+a,
    Metric.mem_thickening_iff.mpr ⟨1,by simp [centres],?_⟩,a^2/2,?_,by positivity,?_⟩
  · simpa only [Real.dist_eq,add_sub_cancel_left,abs_of_pos ha] using haε
  · simp [objective,show ¬1+a≤-1 by linarith,show 1≤1+a by linarith]
  · nlinarith

-- Infinite points occur in every positive thickening, not only far away.
theorem gap_in_every_thickening (ε : ℝ) (hε : 0<ε) :
    ∃ y∈Metric.thickening ε centres, objective y=⊤ ∧ slope y=0 := by
  let a := min (ε/2) (1/2:ℝ)
  have ha : 0<a := lt_min (by linarith) (by norm_num)
  have ha1 : a≤1/2 := min_le_right _ _
  have haε : a<ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨1-a,Metric.mem_thickening_iff.mpr ⟨1,by simp [centres],?_⟩,?_,?_⟩
  · rw [Real.dist_eq]
    have he : 1-a-1= -a := by ring
    rw [he,abs_neg,abs_of_pos ha]
    exact haε
  · simp [objective,show ¬1-a≤-1 by linarith,show ¬1≤1-a by linarith]
  · simp [slope,show ¬1-a≤-1 by linarith,show ¬1≤1-a by linarith]

example : objective (3/2)=((1/8:ℝ):EReal) ∧ (0:ℝ)<1/8 ∧ (1/8:ℝ)<1 := by
  norm_num [objective]

-- Empty compact sets retain a vacuous finite-band inequality.
example : ∃ ε>0, ∃ η>0, ∃ A>0,
    ∀ y∈Metric.thickening ε (∅:Set ℝ), ∀ b : ℝ, objective y=(b:EReal) →
      0<b → b<η → 1≤ENNReal.ofReal (A/(2*Real.sqrt b))*slope y := by
  simpa only [sub_zero,zero_add] using
    (isCompact_empty : IsCompact (∅:Set ℝ)).exists_uniform_sqrt_kl_inequality_ereal
      (F := objective) (slope := slope) (ℓ := 0) (by simp) (by simp)

def orbit (n : ℕ) : ℝ := 1+(1/2:ℝ)^n
def values (n : ℕ) : ℝ := ((1/2:ℝ)^n)^2/2
private theorem power_pos (n : ℕ) : 0<(1/2:ℝ)^n := pow_pos (by norm_num) n
private theorem orbit_step (n : ℕ) : dist (orbit (n+1)) (orbit n)=(1/2:ℝ)^n/2 := by
  rw [Real.dist_eq]
  have he : orbit (n+1)-orbit n= -((1/2:ℝ)^n/2) := by dsimp [orbit];rw [pow_succ];ring
  rw [he,abs_neg,abs_of_pos (by positivity)]

-- No convergence premise is supplied to the new theorem: all orbit compactness,
-- finite values, common cluster levels and local estimates are proved first.
theorem actual_nonterminating_compact_rate : ∃ A>0, ∃ N : ℕ,
    let r := A^2/(4+A^2)
    0≤r ∧ r<1 ∧ (∀ n, values (N+n)≤values N*r^n) ∧
      ∃ p, Tendsto orbit atTop (𝓝 p) ∧ objective p=0 ∧
        ∀ n, dist (orbit (N+n)) p≤Real.sqrt (values N)*(Real.sqrt r)^n/(1-Real.sqrt r) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have hv : Tendsto values atTop (𝓝 (0:ℝ)) := by
    change Tendsto (fun n : ℕ => ((1/2:ℝ)^n)^2/2) atTop (𝓝 0)
    convert (hpow.pow 2).div_const 2 using 1 <;> norm_num
  have hbounded : range orbit ⊆ Icc (1:ℝ) 2 := by
    rintro y ⟨n,rfl⟩
    have hb : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [orbit]
    constructor <;> linarith [power_pos n]
  have hc : IsCompact (closure (range orbit)) := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hbounded isClosed_Icc)
  have hf (n : ℕ) : objective (orbit n)=(values n:EReal) := by
    have hr : 1≤orbit n := by dsimp [orbit];linarith [power_pos n]
    have hl : ¬orbit n≤-1 := by linarith
    rw [objective,if_neg hl,if_pos hr]
    simp only [orbit,values,add_sub_cancel_left]
  have hcluster (p : ℝ) (hp : MapClusterPt p atTop orbit) : objective p=(0:EReal) := by
    -- The compact orbit is in the positive ray. Values identify its cluster level.
    have hpge : 1≤p := isClosed_Ici.mem_of_mapClusterPt hp
      (Eventually.of_forall (fun n => (hbounded (mem_range_self n)).1))
    obtain ⟨α,hα,ha⟩ := hp.tendsto_subseq
    have hpow0 := hpow.comp hα.tendsto_atTop
    have hp1 : p=1 := tendsto_nhds_unique ha (by simpa [orbit,Function.comp_def] using tendsto_const_nhds.add hpow0)
    subst p
    norm_num [objective]
  have hloc (p : ℝ) (hp : MapClusterPt p atTop orbit) : ∃ A>0, ∃ η>0, ∃ U∈𝓝 p,
      ∀ y∈U, ∀ b : ℝ, objective y=(b:EReal) → (0:ℝ)<b → b<0+η →
        1≤ENNReal.ofReal (A/(2*Real.sqrt (b-0)))*slope y := by
    exact ⟨2,by norm_num,1,by norm_num,univ,univ_mem,
      fun y _ b hb hp _ => by simpa only [sub_zero] using finite_sqrt hb hp⟩
  have h := tendsto_geometric_of_local_sqrt_kl_ereal_of_compact
    (z := orbit) (F := objective) (slope := slope) (u := values)
    (μ := 1) (β := 1) (ℓ := 0) hc (by norm_num) (by norm_num) hf
    (fun n => by rw [orbit_step];dsimp [values];rw [pow_succ (1/2:ℝ) n];nlinarith [sq_nonneg ((1/2:ℝ)^n)])
    (fun n => by
      have hr : 1≤orbit (n+1) := by dsimp [orbit];linarith [power_pos (n+1)]
      have hl : ¬orbit (n+1)≤-1 := by linarith
      rw [slope,if_neg hl,if_pos hr,orbit_step]
      apply ENNReal.ofReal_le_ofReal
      dsimp [orbit]
      rw [add_sub_cancel_left,abs_of_pos (power_pos (n+1)),pow_succ]
      exact le_of_eq (by ring)) hv hcluster hloc
  simpa only [sub_zero,div_one,one_pow,mul_one,one_mul] using h

example (n : ℕ) : 0<dist (orbit (n+1)) (orbit n) := by rw [orbit_step];positivity

-- A finite compact orbit in the rational ambient space exercises beta=0.
-- Completeness is obtained from the compact subtype, not an ambient instance.
def rationalOrbit (n : ℕ) : ℚ := if n=0 then 1 else 0
def rationalObjective (x : ℚ) : EReal := if x=0 then 0 else if x=1 then 1 else ⊤
example : ∃ p : ℚ, Tendsto rationalOrbit atTop (𝓝 p) ∧ rationalObjective p=0 := by
  let u : ℕ → ℝ := fun n => if n=0 then 1 else 0
  have hz : Tendsto rationalOrbit atTop (𝓝 (0:ℚ)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [rationalOrbit] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℚ)) atTop (𝓝 0))
  have hu : Tendsto u atTop (𝓝 (0:ℝ)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [u] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hsub : range rationalOrbit ⊆ ({0,1}:Set ℚ) := by
    rintro x ⟨n,rfl⟩
    by_cases hn : n=0 <;> simp [rationalOrbit,hn]
  have hc : IsCompact (closure (range rationalOrbit)) :=
    ((Set.finite_singleton (1:ℚ)).insert 0).isCompact.of_isClosed_subset
      isClosed_closure (closure_minimal hsub ((Set.finite_singleton (1:ℚ)).insert 0).isClosed)
  have hcl (p : ℚ) (hp : MapClusterPt p atTop rationalOrbit) : rationalObjective p=(0:EReal) := by
    obtain ⟨a,ha,hp'⟩ := hp.tendsto_subseq
    have hp0 : p=0 := tendsto_nhds_unique hp' (hz.comp ha.tendsto_atTop)
    simp [hp0,rationalObjective]
  obtain ⟨A,hA,N,hr0,hr1,he,p,hp,hval,hd⟩ :=
    tendsto_geometric_of_local_sqrt_kl_ereal_of_compact
      (z := rationalOrbit) (F := rationalObjective) (slope := fun _ => 0) (u := u)
      (μ := 1) (β := 0) (ℓ := 0) hc (by norm_num) (by norm_num)
      (fun n => by cases n <;> simp [rationalOrbit,rationalObjective,u])
      (fun n => by cases n <;> norm_num [rationalOrbit,u]) (fun _ => by simp) hu hcl
      (fun p _ => by
        refine ⟨1,by norm_num,1/2,by norm_num,univ,univ_mem,?_⟩
        intro y _ b hb hpos hband
        by_cases hy : y=0
        · have hb0 : b=0 := EReal.coe_injective (by simpa [rationalObjective,hy] using hb.symm)
          linarith
        · by_cases hy1 : y=1
          · have hb1 : b=1 := EReal.coe_injective (by simpa [rationalObjective,hy,hy1] using hb.symm)
            linarith
          · simp [rationalObjective,hy,hy1] at hb)
  exact ⟨p,hp,hval⟩

end OptlibRecovery.CompactSqrt
