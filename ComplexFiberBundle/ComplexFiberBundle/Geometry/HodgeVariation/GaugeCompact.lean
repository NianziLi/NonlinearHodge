import ComplexFiberBundle.Geometry.HodgeVariation.GaugeExtraction
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeMatrixLimit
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

variable {X ι L E : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}
variable {e : L ≃ₗ[ℂ] E} {A : ℕ → ι → ℂ → L →ₗ[ℂ] L}

omit [FiniteDimensional ℂ L] in
/-- A joint limit respects the central frame changes and Higgs equation. -/
theorem MovingAdjoint.limit (h : MovingAdjoint e P A) {B : ι → ℂ → L →ₗ[ℂ] L}
    (ht : ∀ i z, z ∈ (j.e i).target →
      Tendsto (fun p : ℕ × ℂ => readMap e (A p.1 i p.2))
        (atTop ×ˢ 𝓝 z) (𝓝 (readMap e (B i z)))) :
    HolIntertwiner P B := by
  constructor
  · intro i z hz u l
    have hc := joint_locally_uniform (F := fun n z => readMap e (A n i z))
      (f := fun z => readMap e (B i z)) (j.e i).open_target (ht i)
    have hd := holomorphic_limit (j.e i).open_target hc (h.hol i) hz
    let lin := (l.comp e.symm.toLinearMap).toContinuousLinearMap
    have hlin (x : L) : lin (e x) = l x := by
      change l (e.symm (e x)) = _
      simp
    simpa only [Function.comp_def,readMap_apply,LinearEquiv.symm_apply_apply,hlin] using
      lin.differentiableAt.comp z (hd.clm_apply (differentiableAt_const (e u)))
  · intro i k x hi hk u
    obtain ⟨φ,T,S,hφ,hT,hS,he⟩ := h.glue i k x hi hk
    have hk' := (ht k _ ((j.e k).map_source hk)).comp (tendsto_fst.prodMk hφ)
    have hl := tendsto_apply_linear (tendsto_frameAction hT hS) hk'
    have hr := ht i _ ((j.e i).map_source hi)
    have heq := tendsto_nhds_unique hr (hl.congr' (he.mono fun _ hp => hp.symm))
    have he' := DFunLike.congr_fun heq (e (J.g i k x u))
    apply e.injective
    simpa only [frameAction_apply,ContinuousLinearMap.comp_apply,readMap_apply,
      LinearEquiv.symm_apply_apply,LinearEquiv.coe_coe] using he'
  · intro i z hz u
    obtain ⟨a,b,ha,hb,he⟩ := h.higgs i z hz
    have hA := joint_at_point (F := fun n z => readMap e (A n i z))
      (f := fun z => readMap e (B i z)) (ht i z hz)
    have hAu : Tendsto (fun n => e (A n i z u)) atTop (𝓝 (e (B i z u))) := by
      simpa only [readMap_apply,LinearEquiv.symm_apply_apply] using
        tendsto_apply_linear hA (tendsto_const_nhds (x := e u))
    have hbr := tendsto_bracket ha
      (show Tendsto (fun _ : ℕ => e u) atTop (𝓝 (e u)) from tendsto_const_nhds)
    have hl : Tendsto (fun n => e (A n i z ⁅a n,u⁆)) atTop
        (𝓝 (e (B i z ⁅higgsPart P i z,u⁆))) := by
      simpa only [readMap_apply,LinearEquiv.symm_apply_apply] using tendsto_apply_linear hA hbr
    apply e.injective
    exact tendsto_nhds_unique (hl.congr' (he.mono fun _ hn => congrArg e (hn u)))
      (tendsto_bracket hb hAu)

omit [FiniteDimensional ℂ L] in
/-- Normalized compactness for adjoint matrices in moving holomorphic
coordinates. If no bounded subsequence is selected, the rescaling goes
to zero and the limiting intertwiner is nonzero. -/
theorem MovingAdjoint.compact [CompactSpace X] (h : MovingAdjoint e P A) :
    ∃ (m : ℕ → ℕ) (r : ℕ → ℝ) (B : ι → ℂ → L →ₗ[ℂ] L),
      StrictMono m ∧ (∀ n, 0 < r n) ∧ HolIntertwiner P B ∧
      ((∀ n, r n = 1) ∨ (Tendsto r atTop (𝓝 0) ∧
        ∃ i z, z ∈ (j.e i).target ∧ B i z ≠ 0)) ∧
      (∀ i z, z ∈ (j.e i).target → ∀ u (l : L →ₗ[ℂ] ℂ),
        Tendsto (fun n => (r n : ℂ) * l (A (m n) i z u)) atTop (𝓝 (l (B i z u)))) ∧
      (∀ i, TendstoLocallyUniformlyOn (fun n z => (r n : ℂ) • readMap e (A (m n) i z))
        (fun z => readMap e (B i z)) atTop (j.e i).target) ∧
      (∀ i k, TendstoLocallyUniformlyOn
        (fun n => iteratedDeriv k (fun z => (r n : ℂ) • readMap e (A (m n) i z)))
        (iteratedDeriv k (fun z => readMap e (B i z))) atTop (j.e i).target) := by
  obtain ⟨m,r,F,hm,hr,hcases,hF⟩ := h.sections.extract
  let B (i : ι) (z : ℂ) := writeMap e (F i z)
  let C (n : ℕ) (i : ι) (z : ℂ) := (r n : ℂ) • A (m n) i z
  have hC : MovingAdjoint e P C := h.scaled hm r
  have hB (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      Tendsto (fun p : ℕ × ℂ => readMap e (C p.1 i p.2))
        (atTop ×ˢ 𝓝 z) (𝓝 (readMap e (B i z))) := by
    simpa only [C,B,readMap_smul,read_write] using hF i z hz
  have hc (i : ι) := joint_locally_uniform (F := fun n z => readMap e (C n i z))
      (f := fun z => readMap e (B i z)) (j.e i).open_target (hB i)
  refine ⟨m,r,B,hm,hr,hC.limit hB,?_,?_,?_,?_⟩
  · rcases hcases with ho | ⟨ht,i,z,hz,hn⟩
    · exact Or.inl ho
    refine Or.inr ⟨ht,i,z,hz,?_⟩
    intro he
    apply hn
    rw [← read_write e (F i z)]
    change readMap e (B i z) = 0
    rw [he]
    ext
    simp
  · intro i z hz u l
    have ht := joint_at_point (F := fun n z => readMap e (C n i z))
      (f := fun z => readMap e (B i z)) (hB i z hz)
    simpa only [C,LinearMap.smul_apply,map_smul,smul_eq_mul] using scalar_read_limit ht u l
  · intro i
    simpa only [C,readMap_smul] using hc i
  · intro i k
    simpa only [C,readMap_smul] using
      holomorphic_jet_limit (j.e i).open_target (hc i) (hC.hol i) k

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
