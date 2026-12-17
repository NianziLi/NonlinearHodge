import ComplexFiberBundle.Geometry.HodgeVariation.SmoothMarkedBranch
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

def SmoothRelativeTwist (ss : SemisimpleGroup G) : Prop :=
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
          (legal s).OriginalSlices ss (χ s) (H s) K σ
            (fixed_at_origin A genus L ss H K σ hh s) (hv s) δ O h.charts) →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧ ScalarReadout ss R σ (neg_ne_zero.mpr factor_nonzero) F ∧
        ∀ s,
          let J := (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) s).trans
            ((legal s).originalMap ss (χ s) (H s))
          let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          (∀ z, F (put ss R m s z) = (J z).val) ∧
          SmoothInCharts J ((R s).actualPlots ss) ∧
          (∀ x : (R s).actual ss,
            ∀ q : MarkedPair J ((R s).actualPlots ss) ((R s).projection ss) (R s).N x,
              q.k.SmoothBeta ∧ q.k.SmoothKS) ∧
          ∀ x : (R s).actual ss,
            ∃ q : MarkedPair J ((R s).actualPlots ss) ((R s).projection ss) (R s).N x,
              RadialCoordinates.Compatible.SmoothBranch.{u,v,_,uE,uO} (legal s) ss (χ s) (H s) q

theorem smooth_relative_twist (ss : SemisimpleGroup G) :
    SmoothRelativeTwist.{u,v,l,uE,uO} A genus L ss := by
  unfold SmoothRelativeTwist
  intro R c legal H Y χ K σ hh hi hv bg hF ct
  obtain ⟨m,F,hb,hr,h⟩ := realized_twist.{u,v,l,uE,uO} A genus L ss H χ K σ hh hi hv bg hF ct
  let _ := naturalTopology ss R m
  refine ⟨m,F,hb,hr,?_⟩
  intro s J _
  obtain ⟨ho,he,hx⟩ := h s
  have ha := neg_ne_zero.mpr factor_nonzero
  have hsm := smooth_in_original ss R c legal H χ K σ hh hv bg s
  have hs : SmoothInCharts J ((R s).actualPlots ss) :=
    smooth_precompose A L _ _ (scaled_patch_iff ss R ha s) _ hsm
  refine ⟨ho,he,hs,?_,?_⟩
  · intro x q
    have hbase : (J (q.C.c q.a)).val.val.1 = (R s).projection ss x := by
      rw [q.point]
      exact onOriginal_base ss R c (changesOf R c legal) H χ s (scalePatch ss R ha s x)
    have hp : ParamStable ((R s).actualPlots ss) :=
      sumPlots.stable (fun _ : bundleLabels A genus L s ss =>
        stable_subplots _ _)
    exact ⟨q.k.smooth_beta genus ss hs hbase hp,q.k.smooth_ks genus ss hs hbase hp⟩
  · intro x
    obtain ⟨q,hq⟩ := hx x
    exact ⟨q,(legal s).smooth_branch ss (χ s) (H s) q hq⟩

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
