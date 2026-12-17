import ComplexFiberBundle.Geometry.HodgeVariation.JointSobolevMap
import ComplexFiberBundle.Geometry.HodgeVariation.RawJointMeasurements
import ComplexFiberBundle.Geometry.HodgeVariation.MixedReading
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitRegularity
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
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
open CompactJet MeasureTheory
variable (C : Coordinates A H e D) (M : HitchinConnection P D)


open LinearizedHodge SmoothKernel

variable {α : Type*} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)}
    {k : ℕ} (i : α → ι)
    {T : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ k}
    {t : MixedForm J →ₗ[ℂ] MixedArray L μ k}
    (hT : ∀ m b p, FullRows i (T (baseForm m,b,p)) (C.rawRead M m b p))

include hT in
theorem drop_measurement {T' : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ (k+1)}
    (hT' : ∀ m b p, FullRows i (T' (baseForm m,b,p)) (C.rawRead M m b p)) :
    ∃ l : Measured T' →L[ℂ] Measured T, ∀ x, l (measureIn T' x) = measureIn T x := by
  apply lift_to_measured T' T LinearMap.id
  intro x hx
  apply piLp_bound
  intro a
  apply piLp_bound
  intro r
  let r' : Index (k+1) := ⟨r.1.castSucc,r.2⟩
  refine ⟨1,fun n => ?_⟩
  have he : T (x n) a r = T' (x n) a r' := by
    apply Lp.ext
    have hr := hT (baseRead (x n).1) (x n).2.1 (x n).2.2 a r
    have hs := hT' (baseRead (x n).1) (x n).2.1 (x n).2.2 a r'
    filter_upwards [hr,hs] with z hz hz'
    exact hz.trans hz'.symm
  change ‖T (x n) a r‖ ≤ 1
  rw [he]
  exact (PiLp.norm_apply_le (T' (x n) a) r').trans
    ((PiLp.norm_apply_le (T' (x n)) a).trans (hx n))

include hT in
theorem smooth_kernel_density [CompactSpace S] [T2Space S]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    {m : ℕ} {t₀ : MixedForm J →ₗ[ℂ] MixedArray L μ m}
    (D₀ : Measured T →L[ℂ] Measured t₀) (R : Measured t₀ →L[ℂ] Measured T)
    (hD : ∀ x, D₀ (measureIn T x) = measureIn t₀ (jointErrorMap P x))
    (hR : ∀ η, R (measureIn t₀ η) = measureIn T (0,GaugeSource.rightInverse P h η))
    (z : Measured T) (hz : D₀ z = 0) :
    z.val ∈ closure {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)} := by
  let A : Set (FullArray Z μ k) := {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)}
  let f := fun u : Measured T => (u - R (D₀ u)).val
  have hcont : Continuous f :=
    continuous_subtype_val.comp (continuous_id.sub (R.continuous.comp D₀.continuous))
  have hf : ∀ u : Measured T, f u ∈ closure A := by
    apply isClosed_property (dense_measureIn T) (isClosed_closure.preimage hcont)
    intro x
    apply subset_closure
    let v := GaugeSource.rightInverse P h (jointErrorMap P x)
    let q := baseRead x.1
    have hc := remove_error (jointErrorMap_spec P q x.2.1 x.2.2)
      (GaugeSource.rightInverse_spec P h (jointErrorMap P x))
    refine ⟨cycleOf hc,?_⟩
    have he : f (measureIn T x) = T (baseForm q,x.2.1 - v.1,x.2.2 - v.2) := by
      unfold f
      rw [hD,hR]
      change T x - T (0,v) = _
      rw [← map_sub]
      congr 1
      exact Prod.ext (sub_zero x.1) rfl
    rw [he]
    exact hT q (x.2.1 - v.1) (x.2.2 - v.2)
  have he : f z = z.val := by simp only [f,hz,map_zero,sub_zero]
  rw [← he]
  exact hf z

include hT in
theorem smooth_high_lift {m : ℕ}
    {T' : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ (k+1)}
    {t' : MixedForm J →ₗ[ℂ] MixedArray L μ m}
    (K : Measured T' →L[ℂ] Measured t') (l : Measured T' →L[ℂ] Measured T)
    (hK : ∀ x, K (measureIn T' x) = measureIn t' (jointErrorMap P x))
    (hl : ∀ x, l (measureIn T' x) = measureIn T x)
    (s : semiharmonicTriples P) :
    ∃ x, K x = 0 ∧ FullRows i (l x).val (C.semiRead M s) := by
  obtain ⟨m,b,p,h,he⟩ := (fromSemiharmonic P s).property
  have hs : fromSemiharmonic P s = cycleOf h := Subtype.ext he
  refine ⟨measureIn T' (baseForm m,b,p),?_,?_⟩
  · rw [hK,(jointErrorMap_zero P m b p).mpr h,map_zero]
  · rw [hl,← jointRead_semi,hs]
    exact hT m b p


open private commute_chern derivative_bracket from
  ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
open RotateSemiharmonicLift.HiggsData

include M in
theorem velocity_deformation (V : TangentField j) (s : Sec J)
    (m : BeltramiRep j) (b : Bar J) (p : Hol J)
    (hm : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (m.v i z))
    (hb : ∀ i z, z ∈ (j.e i).target → DbarAt (s.val i) z
      (b.val i z - ⁅adjointPart P i z,V.v i z • higgsPart P i z⁆))
    (hp : ∀ i z, z ∈ (j.e i).target →
      ChernAt P i (fun w => V.v i w • higgsPart P i w) z
        (p.val i z - ⁅higgsPart P i z,s.val i z⁆)) : DeformationEquation P m b p := by
  let u := contraction P V
  let t := p - (gaugeD P s).2
  have ht (i z) (hz : z ∈ (j.e i).target) :
      ChernAt P i (u.val i) z (t.val i z) := by
    change ChernAt P i _ z (p.val i z - (gaugeD P s).2.val i z)
    rw [gaugeD_bracket]
    exact hp i z hz
  have hu (i z) (hz : z ∈ (j.e i).target) :
      DbarAt (u.val i) z ((contractedHiggs P m).val i z) := by
    have he := barTimesVector (hm i z hz) (M.holomorphic i z hz)
    rw [smul_zero,add_zero] at he
    exact he
  intro i z hz
  obtain ⟨d,hd,h⟩ := commute_chern M u t ht (contractedHiggs P m) hu i z hz
  refine ⟨d,hd,?_⟩
  have h₀ : ⁅higgsPart P i z,u.val i z⁆ = 0 := by
    change ⁅higgsPart P i z,V.v i z • higgsPart P i z⁆ = 0
    rw [lie_smul,lie_self,smul_zero]
  rw [lie_lie,h₀,lie_zero,sub_zero] at h
  have hs := derivative_bracket (M.holomorphic i z hz) (hb i z hz)
  rw [zero_lie,zero_add,lie_sub] at hs
  have he (w : ℂ) : t.val i w + ⁅higgsPart P i w,s.val i w⁆ = p.val i w := by
    change p.val i w - (gaugeD P s).2.val i w + _ = _
    rw [gaugeD_bracket,sub_add_cancel]
  have hx := DbarAt.add h hs
  rw [show (fun w => t.val i w + ⁅higgsPart P i w,s.val i w⁆) = p.val i from funext he] at hx
  convert hx using 1
  change _ = ⁅higgsPart P i z,⁅adjointPart P i z,V.v i z • higgsPart P i z⁆⁆ + d +
    (⁅higgsPart P i z,b.val i z⁆ - ⁅higgsPart P i z,⁅adjointPart P i z,V.v i z • higgsPart P i z⁆⁆)
  abel

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
