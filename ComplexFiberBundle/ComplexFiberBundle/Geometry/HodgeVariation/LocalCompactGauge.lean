import ComplexFiberBundle.Geometry.HodgeVariation.TransportCompactChoice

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

/-- Local smooth witnesses for compactness of the proposed adjoint. -/
def LocalCompactFrame (R : CompactReduction J') (T : ℂ → L → L)
    (F : ℂ → L ≃ₗ[ℂ] L) (w : ℂ) : Prop :=
  (∀ u, SmoothAt (fun y => F y u) w) ∧
  (∀ u, SmoothAt (fun y => (F y).symm u) w) ∧
  (∀ u v, F w ⁅u,v⁆ = ⁅F w u,F w v⁆) ∧
  (∀ u, T w (F w u) = F w (-R.cartan u))

namespace CompactGauge

private def plane : CurveAtlas ℂ Unit where
  e _ := OpenPartialHomeomorph.refl ℂ
  cover _ := ⟨(),Set.mem_univ _⟩
  compatible _ _ _ _ _ := differentiableAt_id

private def plain (L : Type*) [LieRing L] [LieAlgebra ℂ L] : AdjointFrames plane L where
  g _ _ _ := LinearEquiv.refl ℂ L
  unitLaw _ _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ _ := rfl
  bracket _ _ _ _ _ _ _ := rfl
  hol _ _ _ _ _ _ _ := differentiableAt_const _

private def model (R : CompactReduction J') (F : ℂ → L ≃ₗ[ℂ] L)
    (hs : ∀ w u, SmoothAt (fun y => F y u) w)
    (hi : ∀ w u, SmoothAt (fun y => (F y).symm u) w)
    (hl : ∀ w u v, F w ⁅u,v⁆ = ⁅F w u,F w v⁆)
    (hp : ∀ w u v, R.pair (F w u) (F w v) = R.pair u v) :
    HiggsData (plain L) where
  H := {
    a := fun _ _ => 0
    off := fun _ _ _ => rfl
    hol := fun _ _ _ _ => differentiableAt_const _
    glue := by intros; simp }
  reduction := {
    pair := R.pair
    symmetric := R.symmetric
    adInvariant := R.adInvariant
    cartan := R.cartan
    square := R.square
    cartanLie := R.cartanLie
    cartanReal := R.cartanReal
    positive := R.positive
    frame := fun _ => F
    frameSmooth := fun _ w _ => hs w
    inverseSmooth := fun _ w _ => hi w
    frameLie := fun _ w _ => hl w
    framePair := fun _ w _ => hp w
    transitionPair := fun _ _ _ _ _ _ _ => rfl
    compactTransition := by
      intro _ _ x _ _ u
      change R.cartan ((F x).symm (F x u)) = (F x).symm (F x (R.cartan u))
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] }

/-- Pointwise characterization involving no choices of frames. -/
def Characterizes (A T : L → L) (s : L) : Prop :=
  A s = s ∧ ∀ x, evolve (doubled s) 1 x = T (A x)

private theorem unique_characterization [IsKilling ℂ L]
    (P Q : HiggsData J) (h : Q.reduction.pair = P.reduction.pair)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (s t : L) (hs : Characterizes (P.dag i z) (Q.dag i z) s)
    (ht : Characterizes (P.dag i z) (Q.dag i z) t) : s = t := by
  have e (a : L) (ha : Characterizes (P.dag i z) (Q.dag i z) a) :
      P.dag i z a = a ∧ ExpActs (doubleAd a) (changeOp P Q i z) := by
    refine ⟨ha.1,?_⟩
    intro x l
    have he : doubleAd a = doubled a := by
      ext y
      rw [doubleAd_apply,doubled_apply,two_smul]
    rw [he,change_apply,← ha.2]
    exact exp_series _ _ _
  exact (unique_hermitian_exponential P Q i z hz h).unique (e s hs) (e t ht)

/-- The relative Hermitian generator can be found on a neighborhood of
each point by smoothly retracting the plane into the local chart. -/
theorem local_gauge [IsKilling ℂ L]
    (P : HiggsData J) (C : HitchinConnection P D)
    (R : CompactReduction J') (hp : R.pair = P.reduction.pair)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (T : ℂ → L → L) (F : ℂ → L ≃ₗ[ℂ] L)
    (hf : ∀ᶠ w in 𝓝 z, LocalCompactFrame R T F w) :
    ∃ s : ℂ → L, ∀ᶠ w in 𝓝 z,
      SmoothAt s w ∧ (∀ v, Characterizes (P.dag i w) (T w) v ↔ v = s w) ∧
      ∀ v, T w (evolve (ad ℂ L (s w)) 1 v) = evolve (ad ℂ L (s w)) 1 (P.dag i w v) := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hf.and ((j.e i).open_target.mem_nhds hz))
  obtain ⟨f,hs,hu',he⟩ := local_retraction ho hu
  have h (w : ℂ) : LocalCompactFrame R T F (f w) ∧ f w ∈ (j.e i).target := hU (hu' w)
  let A := model P.reduction (fun w => P.reduction.frame i (f w))
    (fun w u l => (P.reduction.frameSmooth i _ (h w).2 u l).comp w hs.contDiffAt)
    (fun w u l => (P.reduction.inverseSmooth i _ (h w).2 u l).comp w hs.contDiffAt)
    (fun w => P.reduction.frameLie i _ (h w).2)
    (fun w => P.reduction.framePair i _ (h w).2)
  let B := model R (fun w => F (f w))
    (fun w u l => ((h w).1.1 u l).comp w hs.contDiffAt)
    (fun w u l => ((h w).1.2.1 u l).comp w hs.contDiffAt)
    (fun w => (h w).1.2.2.1) (fun w u v => by
      rw [hp]
      exact frame_preserves_killing P C _ (h w).1.2.2.1 u v)
  have hp' : B.reduction.pair = A.reduction.pair := hp
  obtain ⟨s,hs',hq⟩ := generator_exists A B hp'
  refine ⟨s.val (),?_⟩
  filter_upwards [he,hf] with w hw hfw
  have hw' : w ∈ (plane.e ()).target := Set.mem_univ _
  change f w = w at hw
  have ha : ⇑(A.dag () w) = ⇑(P.dag i w) := by
    change ⇑(P.dag i (f w)) = _
    rw [hw]
  have hb : ⇑(B.dag () w) = T w := by
    funext v
    change F (f w) (-R.cartan ((F (f w)).symm v)) = _
    rw [hw,← hfw.2.2.2,LinearEquiv.apply_symm_apply]
  rw [← ha,← hb]
  refine ⟨s.property.2.1 () w hw',?_,dag_frame s hs' hw' (hq () w hw')⟩
  have hc : Characterizes (A.dag () w) (B.dag () w) (s.val () w) :=
    ⟨hs' () w,fun x => DFunLike.congr_fun (hq () w hw') x⟩
  exact fun v => ⟨fun hv => unique_characterization A B hp' () w hw' v _ hv hc,
    fun e => e.symm ▸ hc⟩

end CompactGauge

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic
