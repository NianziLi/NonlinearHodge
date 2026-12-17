import ComplexFiberBundle.Geometry.HodgeVariation.GlueCompactGauge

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
variable {κ : Type*} {j' : CurveAtlas X κ} {J' : AdjointFrames j' L}

/-- Transport compact reductions across a smooth identification of two
adjoint bundles in arbitrary atlases. No containment of chart domains
and no global common choice of compact frames is required. -/
theorem transport_moving_reduction (P : HiggsData J) (C : HitchinConnection P D)
    (R : CompactReduction J') (hp : R.pair = P.reduction.pair)
    (E : ι → κ → X → L ≃ₗ[ℂ] L)
    (hσ : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    (he : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun w => l (E i k ((j.e i).symm w) v)) z ∧
      ContDiffAt ℝ ∞ (fun w => l ((E i k ((j.e i).symm w)).symm v)) z)
    (hl : ∀ i k x u v, E i k x ⁅u,v⁆ = ⁅E i k x u,E i k x v⁆)
    (hg : ∀ i k a b x, x ∈ (j.e i).source → x ∈ (j'.e k).source →
      x ∈ (j.e a).source → x ∈ (j'.e b).source → ∀ v,
      E i k x (J'.g k b x v) = J.g i a x (E a b x v)) :
    ∃ K : Choices P, ∀ i k x, x ∈ (j.e i).source → x ∈ (j'.e k).source → ∀ v,
      (alter P K).dag i (j.e i x) (E i k x v) = E i k x (R.adj k (j'.e k x) v) := by
  let Q : HiggsData J' := {
    H := {
      a := fun _ _ => 0
      off := fun _ _ _ => rfl
      hol := fun _ _ _ _ => differentiableAt_const _
      glue := by intros; simp }
    reduction := R }
  choose p h using j'.cover
  let T (i : ι) (z : ℂ) (v : L) :=
    let x := (j.e i).symm z
    E i (p x) x (Q.dag (p x) (j'.e (p x) x) ((E i (p x) x).symm v))
  have ht (i : ι) (k : κ) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j'.e k).source)
      (v : L) : T i (j.e i x) (E i k x v) = E i k x (Q.dag k (j'.e k x) v) := by
    have eq (u : L) : E i (p x) x (J'.g (p x) k x u) = E i k x u := by
      rw [hg i (p x) i k x hi (h x) hi hk,J.unitLaw i x hi]
    simp only [T,(j.e i).left_inv hi]
    rw [← eq v,LinearEquiv.symm_apply_apply,dag_glue Q (p x) k x (h x) hk,eq]
  have ht' (i a : ι) (x : X) (hi : x ∈ (j.e i).source) (ha : x ∈ (j.e a).source) (v : L) :
      T i (j.e i x) (J.g i a x v) = J.g i a x (T a (j.e a x) v) := by
    obtain ⟨k,hk⟩ := j'.cover x
    obtain ⟨u,rfl⟩ := (E a k x).surjective v
    have eq (y : L) : E i k x y = J.g i a x (E a k x y) := by
      rw [← hg i k a k x hi hk ha hk,J'.unitLaw k x hk]
    rw [← eq u,ht i k x hi hk,ht a k x ha hk,eq]
  have hf (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ∃ F : ℂ → L ≃ₗ[ℂ] L, ∀ᶠ w in 𝓝 z, LocalCompactFrame R (T i) F w := by
    obtain ⟨k,hk⟩ := j'.cover ((j.e i).symm z)
    let y := (j.e i).symm
    let σ (w : ℂ) := j'.e k (y w)
    let A (w : ℂ) := E i k (y w)
    let B (w : ℂ) := R.frame k (σ w)
    refine ⟨fun w => (B w).trans (A w),?_⟩
    filter_upwards [(j.e i).open_target.mem_nhds hz,
      ((j.e i).symm.continuousAt hz).eventually ((j'.e k).open_source.mem_nhds hk)] with w hw hw'
    have hσ' : ContDiffAt ℝ ∞ σ w := hσ i k w hw hw'
    have hwk : σ w ∈ (j'.e k).target := (j'.e k).map_source hw'
    refine ⟨?_,?_,?_,?_⟩
    · intro u
      apply SmoothAt.apply (A := A) (f := fun a => B a u)
      · exact fun l => (R.frameSmooth k _ hwk u l).comp w hσ'
      · exact fun v l => (he i k w hw hw' v l).1
    · intro u
      apply SmoothAt.apply (A := fun a => (B a).symm) (f := fun a => (A a).symm u)
      · exact fun l => (he i k w hw hw' u l).2
      · exact fun v l => (R.inverseSmooth k _ hwk v l).comp w hσ'
    · intro u v
      simp only [LinearEquiv.trans_apply,A,B,R.frameLie k _ hwk,hl]
    · intro u
      have hu := ht i k (y w) ((j.e i).map_target hw) hw' (B w u)
      rw [show j.e i (y w) = w from (j.e i).right_inv hw] at hu
      have e : Q.dag k (σ w) (B w u) = B w (-R.cartan u) := by
        change B w (-R.cartan ((B w).symm (B w u))) = _
        rw [LinearEquiv.symm_apply_apply]
      exact hu.trans (congrArg (A w) e)
  obtain ⟨K,hK⟩ := choice_of_local_frames P C R hp T ht' hf
  refine ⟨K,?_⟩
  intro i k x hi hk v
  rw [hK i _ ((j.e i).map_source hi)]
  exact ht i k x hi hk v

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic
