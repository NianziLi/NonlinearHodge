import ComplexFiberBundle.Geometry.HodgeVariation.GlobalSignedNorm
import ComplexFiberBundle.Geometry.HodgeVariation.MovingSignedReduction
import ComplexFiberBundle.Geometry.HodgeVariation.ClassKernel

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

universe u v w uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    (K : Subgroup G) (σ : Cartan L K)

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

include hc in
/-- Lift one fixed-curve Hodge reading to an actual signed harmonic
solution and its normalized integral. The inverse scaling is taken on
the original good locus. -/
theorem energy_of_good (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 ∈ R.N.domain)
    (δ : bundleLabels A genus L s ss)
    (y : GoodFiber (ℂ × Coord d) (rep δ).A (c (R.φ ⟨x.val.1,hx⟩)) (hodgeGroup L) 1)
    (h : reads (H:=hodgeGroup L) (k:=(1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      y.val.val (markedClass R.N x hx)) :
    ∃ v : ℝ, energyReading genus ss K σ x v := by
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  let _ := charts A (Common.fiber_nonempty genus) s
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : LocallyPathConnectedSpace (CurveFiber f s) := ChartedSpace.locallyPathConnectedSpace ℂ _
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let _ : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  let t := R.φ ⟨x.val.1,hx⟩
  let H := scaleGood (neg_ne_zero.mpr factor_nonzero) (ℂ × Coord d)
    (rep δ).A (c t) (hodgeGroup L) 1
  obtain ⟨w,rfl⟩ := H.surjective y
  obtain ⟨r,hr⟩ := Quot.exists_rep w.val.val
  change reads _ _ _ (scaleClass (neg_ne_zero.mpr factor_nonzero) w.val.val) _ at h
  rw [← hr] at h
  have hr' : ClassReading (rep δ).A (Isom.rescale (-higgsFactor) r.val)
      (hodgeGroup L) 1 σ.adjoint K (LieCharts.ofComplex e L) (markedClass R.N x hx) := h
  obtain ⟨a,ha,T,hT,f',hf⟩ := hr'.exists_connection
  obtain ⟨l,hl,U,P,C,hC,_⟩ := FramedAtlas.moving_signed_reduction (rep δ).pr
    (hc.center_curve_compatible t) σ ss w.val r hr (markedClass R.N x hx) T
    ⟨hT,a,f',ha,hf⟩
  obtain ⟨N⟩ := partition_exists l
  exact ⟨fixedNorm N P,s,R,κ,c,hc,hx,δ,l,r.val,U,_,P,_,C,N,hl,r.property.1,hC,rfl⟩

include hc in
theorem energy_of_origin (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 = s)
    (H : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)
    (hh : AtOrigin ss H K σ) :
    ∃ v : ℝ, energyReading genus ss K σ x v := by
  subst s
  let y : FiberSpace L (curveCoordinates A) x.val.1 := ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := H.surjective y
  have he : markedClass R.N x R.N.mem = flatValue (H z) := by
    rw [hz,markedClass_eq]
    exact congrArg flatValue (congrArg Prod.snd ((flatProduct R.N L).normal y))
  have hr := hc.read_origin ss H K σ hh z
  rw [← he] at hr
  rcases z with ⟨⟨δ,t,w⟩,ht⟩
  have et : t = (⟨x.val.1,R.N.mem⟩ : ↥R.N.domain) := Subtype.ext ht
  subst t
  let z : R.actual ss := ⟨δ,⟨x.val.1,R.N.mem⟩,w⟩
  exact hc.energy_of_good ss K σ x R.N.mem δ (hc.markedPoint ss z).2.2 hr

/-- Every smooth de Rham point has exactly the stated normalized
energy when the original fixed-fiber Hodge equivalences are given. -/
theorem energyReading.total
    (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type}
    {c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : ∀ s, (R s).Compatible (c s))
    (H : ∀ s, (R s).actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)
    (hh : ∀ s, AtOrigin ss (H s) K σ)
    (x : SmoothPart L (curveCoordinates A)) :
    ∃! v, energyReading genus ss K σ x v := by
  obtain ⟨v,hv⟩ := (hc x.val.1).energy_of_origin ss K σ x rfl (H x.val.1) (hh x.val.1)
  exact ⟨v,hv,fun _ h => energyReading.unique h hv⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
