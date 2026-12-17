import ComplexFiberBundle.Geometry.HodgeVariation.SignedEnergyChange
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRefinementChange
import ComplexFiberBundle.Geometry.HodgeVariation.SignedFixedValues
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
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    (K : Subgroup G) (σ : Cartan L K)
local notation "Λ" => LieCharts.ofComplex e L

omit [T2Space G] [ConnectedSpace G] in
/-- The chart used in the harmonic reading trivializes the actual flat
class by the classifying change of marking. -/
theorem class_in_coordinates (R : RadialCoordinates A genus L s)
    (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 ∈ R.N.domain) :
    markedClass R.N x hx = pullClass Λ (R.α ⟨x.val.1,hx⟩) (transportClass x.val.2) := by
  let a := R.α ⟨x.val.1,hx⟩
  let y := (⟨x,rfl⟩ : FiberSpace L (curveCoordinates A) x.val.1)
  have hh : transportClass x.val.2 = pullClass Λ a.symm (markedClass R.N x hx) := by
    rw [markedClass_eq]
    exact (R.formula ⟨x.val.1,hx⟩ y ((flatProduct R.N L).τ ⟨x,hx⟩).2).mp rfl
  rw [hh]
  exact (pullClass_cancel Λ a.symm a a.symm_apply_apply _).symm

omit [T2Space G] [ConnectedSpace G] in
theorem class_change {s' : S} (R : RadialCoordinates A genus L s)
    (R' : RadialCoordinates A genus L s')
    (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 ∈ R.N.domain)
    (hx' : x.val.1 ∈ R'.N.domain) :
    markedClass R.N x hx =
      pullClass Λ ((R.α ⟨x.val.1,hx⟩).trans (R'.α ⟨x.val.1,hx'⟩).symm)
        (markedClass R'.N x hx') := by
  rw [class_in_coordinates R,class_in_coordinates R']
  have eq (q : FlatClass Λ (CurveFiber f x.val.1)) :
      pullClass Λ (R.α ⟨x.val.1,hx⟩) q =
        pullClass Λ ((R.α ⟨x.val.1,hx⟩).trans (R'.α ⟨x.val.1,hx'⟩).symm)
          (pullClass Λ (R'.α ⟨x.val.1,hx'⟩) q) := by
    refine Quot.inductionOn q ?_
    intro a
    apply congrArg (Quot.mk (Gauge Λ (CurveFiber f s)))
    apply Subtype.ext
    funext z w
    change a.val (R.α ⟨x.val.1,hx⟩ z) (R.α ⟨x.val.1,hx⟩ w) =
      a.val (R'.α ⟨x.val.1,hx'⟩ ((R'.α ⟨x.val.1,hx'⟩).symm (R.α ⟨x.val.1,hx⟩ z)))
        (R'.α ⟨x.val.1,hx'⟩ ((R'.α ⟨x.val.1,hx'⟩).symm (R.α ⟨x.val.1,hx⟩ w)))
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  exact eq _

/-- A value of the normalized wedge integral on an actual marked
harmonic representative. No equality between chart values is built in. -/
def energyReading (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (ss : SemisimpleGroup G) (K : Subgroup G) (σ : Cartan L K)
    (x : SmoothPart L (curveCoordinates A)) (v : ℝ) : Prop :=
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  ∃ (s : S) (R : RadialCoordinates A genus L s)
    (κ : Type) (c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (hc : R.Compatible c) (hx : x.val.1 ∈ R.N.domain)
    (δ : bundleLabels A genus L s ss)
    (l : CurveAtlas (CurveFiber f s) (κ × ℂ))
    (u : FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d))
    (U : FramedAtlas (rep δ).A l (hodgeGroup L) u)
    (J : AdjointFrames l (Coord (LieCharts.ofComplex e L).dim)) (P : HiggsData J)
    (I : PrincipalJet J) (C : HitchinConnection P I) (N : Partition l),
      Refines (hc.centerCurve (R.φ ⟨x.val.1,hx⟩)) l Prod.fst ∧
      fixedPair (rep δ).A (hodgeGroup L) 1 (ℂ × Coord d) u ∧
      FramedAtlas.SignedFrame U (rep δ).pr hg σ (markedClass R.N x hx) C ∧
      fixedNorm N P = v

theorem energyReading.unique {x : SmoothPart L (curveCoordinates A)} {v v' : ℝ}
    {ss : SemisimpleGroup G} {K : Subgroup G} {σ : Cartan L K}
    (h : energyReading genus ss K σ x v) (h' : energyReading genus ss K σ x v') : v = v' := by
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  obtain ⟨s,R,κ,c,hc,hx,δ,l,u,U,J,P,I,C,N,hl,hu,hC,rfl⟩ := h
  obtain ⟨s',R',κ',c',hc',hx',δ',l',u',U',J',P',I',C',N',hl',hu',hC',rfl⟩ := h'
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  exact FramedAtlas.signed_energy_change ((R.α ⟨x.val.1,hx⟩).trans (R'.α ⟨x.val.1,hx'⟩).symm)
    U U' (rep δ).pr (rep δ').pr ss hu hu'
    (hl.curveCompatible (hc.center_curve_compatible _))
    (hl'.curveCompatible (hc'.center_curve_compatible _))
    σ _ _ (class_change R R' x hx hx') (hc.refined_change hc' x.val.1 hx hx' hl hl')
    N N' C C' hC hC'

/-- The energy of a flat class, using the marked harmonic integral.
On the represented locus the set of values is a singleton. -/
def globalEnergy (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (ss : SemisimpleGroup G) (K : Subgroup G) (σ : Cartan L K)
    (x : SmoothPart L (curveCoordinates A)) : ℝ :=
  sSup {v | energyReading genus ss K σ x v}

theorem energyReading.value {x : SmoothPart L (curveCoordinates A)} {v : ℝ}
    {ss : SemisimpleGroup G} {K : Subgroup G} {σ : Cartan L K}
    (h : energyReading genus ss K σ x v) : globalEnergy genus ss K σ x = v := by
  have he : {w | energyReading genus ss K σ x w} = {v} := by
    ext w
    exact ⟨fun h' => energyReading.unique h' h,fun e => (show w = v from e).symm ▸ h⟩
  rw [globalEnergy,he,csSup_singleton]

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
