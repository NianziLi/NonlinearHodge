import ComplexFiberBundle.Geometry.HodgeVariation.MarkedMetricBranch
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace Relative

variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)

open RadialCoordinates.Compatible

def MetricTwist (ss : SemisimpleGroup G) : Prop :=
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    ∀ hh : FixedHodge ss R H K σ,
    FixedInjective ss R K σ →
    ∀ hv : CharacterValues ss R c χ σ.adjoint K,
    Background ss R c χ K σ →
    (∀ s, (R s).FixedFibers ss) →
    (∀ s (δ : bundleLabels A genus L s ss),
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let P := toModel (SmoothModel.rep δ).pr
      ∃ (O : FiniteSlices.{uO,_} (Representatives.ambient hg (c s) P))
        (h : ChosenJointAtlas.{u,v,uE,uO} A genus L ss s δ O),
          (legal s).SmoothSlices ss (χ s) (H s) K σ
            (fixed_at_origin A genus L ss H K σ hh s) (hv s) δ O h.charts) →
    let E := globalEnergy (A:=A) genus ss K σ
    (∀ x v, energyReading genus ss K σ x v ↔ E x = v) ∧
    SmoothEnergy E ∧ IntrinsicMetric E ∧
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧ ScalarReadout ss R σ (neg_ne_zero.mpr factor_nonzero) F ∧
        (∀ s t,
          let J := fun r => (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) r).trans
            ((legal r).originalMap ss (χ r) (H r))
          TwistAgreement ss R s t (J s) (J t)) ∧
        ∀ s,
          let J := (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) s).trans
            ((legal s).originalMap ss (χ s) (H s))
          let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          (∀ z, F (put ss R m s z) = (J z).val) ∧
          SmoothInCharts J ((R s).actualPlots ss) ∧
          ∀ x : (R s).actual ss,
            let P := MarkedPair J ((R s).actualPlots ss) ((R s).projection ss) (R s).N x
            Nonempty P ∧ ∀ q : P, q.k.SmoothBeta ∧ q.k.SmoothKS ∧
              RadialCoordinates.Compatible.MetricBranch.{u,v,uE,uO} (legal s) ss (χ s) (H s) q E

theorem metric_twist (ss : SemisimpleGroup G) :
    MetricTwist.{u,v,l,uE,uO} A genus L ss := by
  unfold MetricTwist
  intro R c legal H Y χ K σ hh hi hv bg hF ct E
  have hE : SmoothEnergy E := smooth_character_energy.{u,v,l,uE,uO}
    A genus L ss H χ K σ hh hi hv bg hF ct E (fun s => (legal s).global_signed_norm ss K σ)
  refine ⟨?_,hE,hE.intrinsic,?_⟩
  · intro x v
    refine ⟨energyReading.value,?_⟩
    intro he
    obtain ⟨w,hw⟩ := (legal x.val.1).energy_of_origin ss K σ x rfl (H x.val.1)
      (fixed_at_origin A genus L ss H K σ hh x.val.1)
    rw [← he,show E x = w from energyReading.value hw]
    exact hw
  have hct (s : S) (δ : bundleLabels A genus L s ss) :
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let P := toModel (SmoothModel.rep δ).pr
      ∃ (O : FiniteSlices.{uO,_} (Representatives.ambient hg (c s) P))
        (h : ChosenJointAtlas.{u,v,uE,uO} A genus L ss s δ O),
          (legal s).OriginalSlices ss (χ s) (H s) K σ
            (fixed_at_origin A genus L ss H K σ hh s) (hv s) δ O h.charts := by
    obtain ⟨O,h,ho⟩ := ct s δ
    exact ⟨O,h,(legal s).smooth_original_slices ss (χ s) (H s) K σ
      (fixed_at_origin A genus L ss H K σ hh s) (hv s) δ O h.charts ho⟩
  obtain ⟨m,F,hb,hr,hc,h⟩ := coherent_twist.{u,v,l,uE,uO} A genus L ss H χ K σ
    hh hi hv bg hF hct
  let _ := naturalTopology ss R m
  refine ⟨m,F,hb,hr,hc,?_⟩
  intro s J inst
  obtain ⟨ho,he,hs,hk,hq⟩ := h s
  refine ⟨ho,he,hs,?_⟩
  intro x P
  obtain ⟨q₀,_⟩ := hq x
  refine ⟨⟨q₀⟩,?_⟩
  intro q
  let _ := (R s).top
  have hat := fixed_at_origin A genus L ss H K σ hh s
  have hχ : CharacterTest (R:=R s) (c:=c s) ss (χ s) K σ := hv s
  have hp := (legal s).normalized_plot ss (χ s) (H s) K σ hat hχ (bg s).2.1 (bg s).1
  refine ⟨(hk x q).1,(hk x q).2,?_⟩
  apply (legal s).metric_branch ss (χ s) (H s) q K σ hat hχ hE hp
  intro _ hg α δ P
  obtain ⟨O,hO,hσ⟩ := hct s δ
  exact ⟨branch_charts ss R c legal χ K σ bg s (hF s) δ,O,hO.charts,
    (legal s).original_configurations ss (χ s) (H s) K σ hat hχ δ O hO.charts hσ⟩

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
