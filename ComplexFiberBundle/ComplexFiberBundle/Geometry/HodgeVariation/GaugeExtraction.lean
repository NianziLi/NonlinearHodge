import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSections
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeMontel
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {j : CurveAtlas X ι} {A : ℕ → ι → ℂ → E}

variable [FiniteDimensional ℂ E]

theorem MovingSections.extract [CompactSpace X] (h : MovingSections j A) :
    ∃ (m : ℕ → ℕ) (r : ℕ → ℝ) (B : ι → ℂ → E),
      StrictMono m ∧ (∀ n, 0 < r n) ∧
      ((∀ n, r n = 1) ∨ (Tendsto r atTop (𝓝 0) ∧
        ∃ i z, z ∈ (j.e i).target ∧ B i z ≠ 0)) ∧
      ∀ i z, z ∈ (j.e i).target →
        Tendsto (fun p : ℕ × ℂ => (r p.1 : ℂ) • A (m p.1) i p.2)
          (atTop ×ˢ 𝓝 z) (𝓝 (B i z)) := by
  classical
  obtain ⟨s,a,K,hK,hS,hcov⟩ := finite_cores j
  have hc : ∀ᶠ n in atTop, ∀ k, ContinuousOn (A n (a k)) (K k) :=
    eventually_all.mpr (fun k => h.continuous_tail _ (hK k) (hS k))
  obtain ⟨m,r,M,hm,hr,hM,hcases⟩ :=
    normalize_cores (f := fun n k => A n (a k)) hK hc
  let C (n : ℕ) (i : ι) (z : ℂ) := (r n : ℂ) • A (m n) i z
  have hC : MovingSections j C := h.scaled hm r
  have hb (k : ↥s) : ∃ V : Set ℂ, IsOpen V ∧ K k ⊆ V ∧ ∃ N : ℝ,
      ∀ᶠ n in atTop, ∀ z ∈ V, DifferentiableAt ℂ (C n (a k)) z ∧ ‖C n (a k) z‖ ≤ N :=
    compact_tail_bound (hK k)
      (fun n z N => DifferentiableAt ℂ (C n (a k)) z ∧ ‖C n (a k) z‖ ≤ N)
      (fun _ _ _ _ ht he => ⟨he.1,he.2.trans ht⟩)
      (fun z hz => hC.local_bound hcov hM _ _ (hS k hz))
  obtain ⟨l,hl,u,hu⟩ := simultaneousMontel (f := fun n k => C n (a k)) hK hb
  have hD : MovingSections j (fun n => C (l n)) := by
    simpa using hC.scaled hl (fun _ => 1)
  have hcu (k : ↥s) : ContinuousOn (u k) (K k) :=
    (hu k).continuousOn (hD.continuous_tail (a k) (hK k) (hS k)).frequently
  choose! B hB using hD.propagate hcov hcu hu
  refine ⟨m ∘ l,r ∘ l,B,hm.comp hl,fun n => hr _,?_,hB⟩
  rcases hcases with ho | ⟨ht,he⟩
  · exact Or.inl (fun _ => ho _)
  right
  refine ⟨ht.comp hl.tendsto_atTop,?_⟩
  by_contra! hzero
  have hz (k : ↥s) (z : ℂ) (hz : z ∈ K k) : u k z = 0 :=
    (tendsto_nhds_unique ((hu k).tendsto_at hz) (joint_at_point
      (F := fun n => C (l n) (a k)) (f := B (a k)) (hB _ _ (hS k hz)))).trans
      (hzero _ _ (hS k hz))
  have hsmall : ∀ᶠ n in atTop, ∀ k z, z ∈ K k → ‖C (l n) (a k) z‖ < 1 := by
    refine eventually_all.mpr fun k => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu k) 1 zero_lt_one] with n hn
    intro z hh
    simpa only [hz k z hh,dist_zero_left] using hn z hh
  obtain ⟨n,hn,k,z,hz',he'⟩ := (hsmall.and (hl.tendsto_atTop.eventually he)).exists
  exact (hn k z hz').ne he'

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
