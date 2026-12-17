import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalGaugeVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.JointClosure
import ComplexFiberBundle.Geometry.HodgeVariation.JointReadDecay
import ComplexFiberBundle.Geometry.HodgeVariation.TangentCompact
import ComplexFiberBundle.Geometry.HodgeVariation.ChernLimit
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeImageClosed
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData


open private correctionBar correctionBar_apply from
  ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

variable {D : PrincipalJet J} (M : HitchinConnection P D)

include M in
/-- Strong convergence of the base vector fields together with the measured joint
velocities suffices to solve the joint gauge equation on smooth coefficients. -/
theorem gauge_sequence [CompactSpace X] [T2Space X]
    (v : ℕ → TangentField j) (V : TangentField j) (u : ℕ → Sec J)
    (m : ℕ → BeltramiRep j) (b : ℕ → Bar J) (p : ℕ → Hol J)
    {μ : BeltramiRep j} {a : Bar J} {ψ : Hol J}
    (h : DeformationEquation P μ a ψ)
    (hμ : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z))
    (h₁ : ∀ n i z, z ∈ (j.e i).target → ScalarBar ((v n).v i) z ((m n).v i z))
    (h₂ : ∀ n i z, z ∈ (j.e i).target →
      DbarAt ((u n).val i) z ((b n).val i z -
        ⁅adjointPart P i z,(v n).v i z • higgsPart P i z⁆))
    (h₃ : ∀ n i z, z ∈ (j.e i).target →
      ChernAt P i (fun w => (v n).v i w • higgsPart P i w) z
        ((p n).val i z - ⁅higgsPart P i z,(u n).val i z⁆))
    (hv : ∀ i K, IsCompact K → K ⊆ (j.e i).target →
      Tendsto (fun n => lpNorm ((v n).v i - V.v i) 2 (volume.restrict K)) atTop (𝓝 0))
    (hm : ∀ i K, IsCompact K → K ⊆ (j.e i).target →
      Tendsto (fun n => lpNorm ((m n).v i - μ.v i) 2 (volume.restrict K)) atTop (𝓝 0))
    (hb : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      Vanishing K (fun n z => l ((b n).val i z - a.val i z)))
    (hp : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      Vanishing K (fun n z => l ((p n).val i z - ψ.val i z))) :
    IsJointGauge P (cycleOf h) := by
  let r := correctionBar P (contraction P V)
  obtain ⟨q,hq⟩ := chernSection P (contraction P V)
  let t n := p n - (gaugeD P (u n)).2
  have ht (n i z) (hz : z ∈ (j.e i).target) :
      ChernAt P i ((contraction P (v n)).val i) z ((t n).val i z) := by
    change ChernAt P i _ z ((p n).val i z - (gaugeD P (u n)).2.val i z)
    rw [gaugeD_bracket]
    exact h₃ n i z hz
  have hr (i z) (hz : z ∈ (j.e i).target) :
      r.val i z = ⁅adjointPart P i z,V.v i z • higgsPart P i z⁆ :=
    correctionBar_apply P (contraction P V) i z hz
  have hbar (i) :
      ChartL2Limit (j.e i).target (fun n => (gaugeD P (u n)).1.val i) ((a-r).val i) := by
    intro K hK hk l
    refine ⟨lp_compact hK (fun z hz =>
      ((a-r).property.2.1 i z (hk hz) l).continuousAt.continuousWithinAt),?_⟩
    have hc : ContinuousOn (fun z => l ⁅adjointPart P i z,higgsPart P i z⁆) K :=
      lie_continuous
        (fun f z hz => ((barStar P ⟨_,q_form P⟩).property.2.1 i z
          (hk hz) f).continuousAt.continuousWithinAt)
        (fun f z hz => ((q_form P).2.1 i z (hk hz) f).continuousAt.continuousWithinAt) l
    have hw : Vanishing K (fun n z => (v n).v i z - V.v i z) :=
      ⟨fun n z hz => (((v n).smooth i z (hk hz)).sub
        (V.smooth i z (hk hz))).continuousAt.continuousWithinAt,hv i K hK hk⟩
    refine (Vanishing.congr ((hb i K hK hk l).sub (hw.mul hK hc) hK) hK
      (g := fun n z => l ((gaugeD P (u n)).1.val i z) - l ((a-r).val i z)) ?_).2
    intro n z hz
    change _ = l ((gaugeD P (u n)).1.val i z) - l (a.val i z - r.val i z)
    rw [LinearizedHodge.dbarUnique P (gaugeD_bar P (u n) i z (hk hz)) (h₂ n i z (hk hz)),hr i z (hk hz)]
    simp only [lie_smul,map_sub,map_smul,smul_eq_mul,sub_mul]
    abel
  have hhol (i) :
      ChartL2Limit (j.e i).target (fun n => (gaugeD P (u n)).2.val i) ((ψ-q).val i) := by
    intro K hK hk l
    refine ⟨lp_compact hK (fun z hz =>
      ((ψ-q).property.2.1 i z (hk hz) l).continuousAt.continuousWithinAt),?_⟩
    have hc := chern_limit M v V m μ h₁ hμ i (hv i) (hm i) t q
      (fun n => ht n i) (hq i) K hK hk l
    refine (Vanishing.congr ((hp i K hK hk l).sub hc hK) hK
      (g := fun n z => l ((gaugeD P (u n)).2.val i z) - l ((ψ-q).val i z)) ?_).2
    intro n z _
    change l ((p n).val i z - ψ.val i z) -
      l ((p n).val i z - (gaugeD P (u n)).2.val i z - q.val i z) =
      l ((gaugeD P (u n)).2.val i z) - l (ψ.val i z - q.val i z)
    simp only [map_sub]
    abel
  obtain ⟨s,hs⟩ := gauge_image_closed P u (a-r) (ψ-q) hbar hhol
  refine ⟨V,s,fun i z hz => ⟨hμ i z hz,?_,?_⟩⟩
  · have he := gaugeD_bar P s i z hz
    rw [hs] at he
    change DbarAt (s.val i) z (a.val i z - r.val i z) at he
    rw [hr i z hz] at he
    exact he
  · have he := gaugeD_bracket P s i z
    rw [hs] at he
    change ψ.val i z - q.val i z = _ at he
    change ChernAt P i _ z (ψ.val i z - ⁅higgsPart P i z,s.val i z⁆)
    rw [← he,sub_sub_cancel]
    exact hq i z hz

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection
open MeasureTheory
variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a)
    (hf : ∀ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
      ∃ X : fields A, ∀ i z, z ∈ (j.e i).target →
        C.field X.val i z = (V.v i z,C.τ.symm (r.val i z)))


open SmoothKernel LinearizedHodge RotateSemiharmonicLift.HiggsData

private lemma sub_vanish {K : Set ℂ} {f : ℕ → ℂ → ℂ}
    (hf : Vanishing K f) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Vanishing K (fun n => f (σ n)) :=
  ⟨fun n => hf.1 (σ n),hf.2.comp hσ.tendsto_atTop⟩

include hg hn hw hf in
/-- A measured smooth joint cycle in the closure of the classical principal
velocities is itself realized by a classical principal field. -/
theorem orbit_regular [CompactSpace S] [T2Space S]
    (hj : ∀ V : TangentField j, (∀ k z, z ∈ (j.e k).target → ScalarBar (V.v k) z 0) →
      ∀ k z, z ∈ (j.e k).target → V.v k z = 0)
    (hcov : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (hm : ∀ a, DiskArea (μ a)) :
    C.OrbitRegular M p i μ n := by
  intro y s hs hcl
  obtain ⟨v,a,q,h,he⟩ := s.property
  have es : s = cycleOf h := Subtype.ext he
  subst s
  obtain ⟨Y,hY,hl⟩ := mem_closure_iff_seq_limit.mp hcl
  change ∀ r, ∃ X : fields A,
    FullRows i (Y r) (readValue C (C.coefficient P) (fixedOrbit A p X)) at hY
  choose X hX using hY
  choose V u m b ψ hv using fun r => C.velocity_form hg hn M (X r)
  have hY' (r) : FullRows i (Y r) (C.rawRead M (m r) (b r) (ψ r)) := by
    intro t j'
    filter_upwards [hX r t j'] with z hz
    refine hz.trans (spatial_congr ?_ (dirs j'))
    filter_upwards [(j.e (i t.1)).open_target.eventually_mem (hw t.1 z.property)] with w hw'
    exact congrArg (projection Z t.2) (hv r (i t.1) w hw').2.2.2
  obtain ⟨hm',hb,hψ⟩ := C.read_decay M i hm hw hcov m b ψ v a q hl hY' hs
  obtain ⟨σ,U,hσ,hU,hV⟩ := tangent_compact hj V m v
    (fun r k z hz => (hv r k z hz).1) hm'
  have hG := gauge_sequence M (V ∘ σ) U (u ∘ σ) (m ∘ σ) (b ∘ σ) (ψ ∘ σ)
    h hU (fun r k z hz => (hv (σ r) k z hz).1)
    (fun r k z hz => (hv (σ r) k z hz).2.1)
    (fun r k z hz => (hv (σ r) k z hz).2.2.1)
    hV (fun k K hK hk => (hm' k K hK hk).comp hσ.tendsto_atTop)
    (fun k K hK hk l => sub_vanish (hb k K hK hk l) hσ)
    (fun k K hK hk l => sub_vanish (hψ k K hK hk l) hσ)
  have hc' : (jointGauges P).mkQ (cycleOf h) = (jointGauges P).mkQ 0 := by
    rw [sameClass_iff,sub_zero]
    exact hG
  obtain ⟨T,hT⟩ := C.gauge_realization hg hn M hf (cycleOf h) 0 hc'
  rw [sub_zero] at hT
  exact ⟨T,cycleOf h,hs,hT⟩

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
