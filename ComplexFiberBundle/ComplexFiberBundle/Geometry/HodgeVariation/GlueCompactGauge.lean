import ComplexFiberBundle.Geometry.HodgeVariation.LocalCompactGauge

noncomputable section

open LieAlgebra Filter
open scoped ContDiff Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {D : PrincipalJet J}

open Evolution
variable {Y κ : Type*} [TopologicalSpace Y] {j' : CurveAtlas Y κ} {J' : AdjointFrames j' L}

namespace CompactGauge

/-- The normalization only sees the pointwise adjoint, so arbitrary
smooth witnesses of compactness produce the same gauge. -/
private def normalizer (A T : L → L) : L := by
  classical
  exact if h : ∃ s, Characterizes A T s then h.choose else 0

private theorem normalizer_eq (A T : L → L) (s : L)
    (h : ∀ v, Characterizes A T v ↔ v = s) : normalizer A T = s := by
  have e : ∃ v, Characterizes A T v := ⟨s,(h s).mpr rfl⟩
  rw [normalizer,dite_eq_left e]
  exact (h _).mp e.choose_spec

private def half (a : L) : L ≃ₗ[ℂ] L where
  toLinearMap := evolve (ad ℂ L a) 1
  invFun := evolve (ad ℂ L a) (-1)
  left_inv x := by
    change evolve _ (-1) (evolve (ad ℂ L a) 1 x) = x
    rw [← evolve_add,neg_add_cancel,evolve_zero]
  right_inv x := by
    change evolve (ad ℂ L a) 1 (evolve _ (-1) x) = x
    rw [← evolve_add,add_neg_cancel,evolve_zero]

private theorem half_lie (a x y : L) : half a ⁅x,y⁆ = ⁅half a x,half a y⁆ := by
  let A := ad ℂ L a
  let f (t : ℝ) := ⁅solve A x t,solve A y t⁆
  have h (t : ℝ) : Velocity f (A (f t)) t := by
    apply ((velocity A x t).lie (velocity A y t)).eq
    exact eq_sub_iff_add_eq.mp (lie_lie a (solve A x t) (solve A y t))
  have e := Evolution.unique h 1
  rw [show f 0 = ⁅x,y⁆ by simp only [f,initial]] at e
  exact e.symm

private theorem half_smooth {s : ℂ → L} {z : ℂ}
    (hs : SmoothAt s z) (v : L) (r : ℝ) :
    SmoothAt (fun w => evolve (ad ℂ L (s w)) r v) z := by
  have h : Smooth s z := hs
  let A : L →ₗ[ℂ] Module.End ℂ L := ad ℂ L
  exact smooth_solve (h.linear A) (u := fun _ => v) (r := fun _ => r)
    (fun _ => contDiffAt_const) contDiffAt_const

private def gauge (P : HiggsData J) (T : ι → ℂ → L → L) (i : ι) (w : ℂ) :=
  half (normalizer (P.dag i w) (T i w))

private theorem gauge_spec (P : HiggsData J) (C : HitchinConnection P D)
    (R : CompactReduction J') (hp : R.pair = P.reduction.pair)
    (T : ι → ℂ → L → L) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (hf : ∃ F : ℂ → L ≃ₗ[ℂ] L, ∀ᶠ w in 𝓝 z, LocalCompactFrame R (T i) F w) :
    (∀ v, SmoothAt (fun w => gauge P T i w v) z) ∧
    (∀ v, SmoothAt (fun w => (gauge P T i w).symm v) z) ∧
    (∀ v, T i z (gauge P T i z v) = gauge P T i z (P.dag i z v)) := by
  let _ : Nonempty X := ⟨(j.e i).symm z⟩
  let _ := killing C
  obtain ⟨F,hf⟩ := hf
  obtain ⟨s,hs⟩ := local_gauge P C R hp i z hz (T i) F hf
  have he : (fun w => normalizer (P.dag i w) (T i w)) =ᶠ[𝓝 z] s := by
    filter_upwards [hs] with w hw
    exact normalizer_eq _ _ _ hw.2.1
  have hh : SmoothAt (fun w => normalizer (P.dag i w) (T i w)) z := by
    intro l
    exact (hs.self_of_nhds.1 l).congr_of_eventuallyEq (he.fun_comp l)
  refine ⟨fun v => half_smooth hh v 1,fun v => half_smooth hh v (-1),?_⟩
  unfold gauge
  rw [he.eq_of_nhds]
  exact hs.self_of_nhds.2.2

end CompactGauge
open CompactGauge

/-- Glue locally smooth compact frames specified up to compact changes,
without requiring a single witness valid over each original chart. -/
theorem choice_of_local_frames (P : HiggsData J) (C : HitchinConnection P D)
    (R : CompactReduction J') (hp : R.pair = P.reduction.pair)
    (T : ι → ℂ → L → L)
    (ht : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source → ∀ v,
      T i (j.e i x) (J.g i k x v) = J.g i k x (T k (j.e k x) v))
    (hf : ∀ i z, z ∈ (j.e i).target →
      ∃ F : ℂ → L ≃ₗ[ℂ] L, ∀ᶠ w in 𝓝 z, LocalCompactFrame R (T i) F w) :
    ∃ K : Choices P, ∀ i z, z ∈ (j.e i).target → ∀ v, (alter P K).dag i z v = T i z v := by
  let F (i : ι) (z : ℂ) := (P.reduction.frame i z).trans (gauge P T i z)
  have hs (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :=
    gauge_spec P C R hp T i z hz (hf i z hz)
  have he (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : L) :
      T i z (F i z v) = F i z (-P.reduction.cartan v) := by
    have e : P.dag i z (P.reduction.frame i z v) =
        P.reduction.frame i z (-P.reduction.cartan v) := by
      change P.reduction.frame i z
        (-P.reduction.cartan ((P.reduction.frame i z).symm (P.reduction.frame i z v))) = _
      rw [LinearEquiv.symm_apply_apply]
    change T i z (gauge P T i z (P.reduction.frame i z v)) = _
    rw [(hs i z hz).2.2,e]
    rfl
  have h : ∃ K : Choices P, ∀ i z, z ∈ (j.e i).target → ∀ v,
      (alter P K).dag i z (F i z v) = F i z (-P.reduction.cartan v) := by
    apply choice_of_killing_frames P C P.reduction rfl F
    · intro i z hz v
      exact SmoothAt.apply (P.reduction.frameSmooth i z hz v) (gauge P T i) (hs i z hz).1
    · intro i z hz v
      exact SmoothAt.apply ((hs i z hz).2.1 v)
        (fun w => (P.reduction.frame i w).symm) (P.reduction.inverseSmooth i z hz)
    · intro i z hz u v
      simp only [F,LinearEquiv.trans_apply,P.reduction.frameLie i z hz,CompactGauge.gauge,half_lie]
    · intro i k x hi hk v
      let a := J.g i k x (F k (j.e k x) v)
      have hu := he i (j.e i x) ((j.e i).map_source hi) ((F i (j.e i x)).symm a)
      rw [LinearEquiv.apply_symm_apply] at hu
      unfold a at hu
      rw [ht i k x hi hk,he k _ ((j.e k).map_source hk),map_neg,map_neg,map_neg] at hu
      apply (F i (j.e i x)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (neg_injective hu).symm
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  intro i z hz v
  obtain ⟨u,rfl⟩ := (F i z).surjective v
  exact (hK i z hz u).trans (he i z hz u).symm

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic
