import ComplexFiberBundle.Geometry.HodgeVariation.SignedConfiguration
import ComplexFiberBundle.Geometry.HodgeVariation.SignedFrameSolution
import ComplexFiberBundle.Geometry.HodgeVariation.RawConfigurationCoordinates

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

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts


open RelativeJoint.Coordinates
variable (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (δ : bundleLabels A genus L s ss)
    (O : FiniteSlices.{uO,_} (Representatives.ambient ((LieCharts.ofComplex e L).complexSemisimple ss)
      c (toModel (SmoothModel.rep δ).pr)))
    (i : O.I)



open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open Dirichlet Dirichlet.Parametric

variable {K σ hc ss χ Hₛ δ O i}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
    {g : ProductGerm.FiberCoordinates D s d₀}
    {u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i)}
    (V : hc.SignedCenter ss χ Hₛ K σ δ O i u (Pi.basisFun ℂ (Fin d)))
    (χ₀ : Coord (O.d i) → Coord g.n)






theorem SignedCenter.signed_frame
    (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩))
    (hu : u 0 = 0) (du : ContinuousAt u 0)
    (he : ∀ᶠ w in 𝓝 0, χ₀ (u w) = euclideanFiber g.n w) :
    let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartRing
    let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartAlgebra
    ∀ᶠ y in 𝓝 0,
      let w := (euclideanFiber g.n).symm (χ₀ y)
      FramedAtlas.SignedFrame (V.U w) (rep δ).pr ((LieCharts.ofComplex e L).complexSemisimple ss) σ (g.value (χ₀ y)) (V.c₁ w) := by
  let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartRing
  let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartAlgebra
  filter_upwards [V.negative_solution g (euclideanFiber g.n) χ₀ h₀ dχ hc₀ hu du he]
    with y hy
  let w := (euclideanFiber g.n).symm (χ₀ y)
  exact ⟨(V.U w).principal_frames_eq (rep δ).pr ss (Pi.basisFun ℂ (Fin d)),(V.fixed w).1,hy⟩

theorem SignedCenter.solves_at
    {κ' M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (F : Dirichlet.Parametric.Family M V.l) (y : Coord (O.d i)) (m : M) (hm : admissible (F.m m) 1)
    (b t : κ × ℂ → ℂ → Coord d)
    (j' : CurveAtlas (CurveFiber f s) κ')
    {r' : FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d)}
    (hr' : fixedPair (rep δ).A (hodgeGroup L) 1 (ℂ × Coord d) r')
    (U' : FramedAtlas (rep δ).A j' (hodgeGroup L) r')
    (hj' : FramedAtlas.CurveCompatible j' (centralSurface A genus s)) :
    let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartRing
    let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartAlgebra
    let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
    let w := (euclideanFiber g.n).symm (χ₀ y)
    ∀ {J' : AdjointFrames j' (Coord (LieCharts.ofComplex e L).dim)} {p' : HiggsData J'} {I' : PrincipalJet J'}
      (C' : HitchinConnection p' I'),
      FramedAtlas.SignedFrame (V.U w) (rep δ).pr ((LieCharts.ofComplex e L).complexSemisimple ss) σ (g.value (χ₀ y)) (V.c₁ w) →
      FramedAtlas.SignedFrame U' (rep δ).pr ((LieCharts.ofComplex e L).complexSemisimple ss) σ (g.value (χ₀ y)) C' →
      MovingRead p' (F.m m) b t →
      ReadsSolution F V.c₁ (fun _ => b) (fun _ => t) (m,w) := by
  let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartRing
  let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartAlgebra
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  intro _ _ _ w J' p' I' C' h₀ h₁ hr
  exact FramedAtlas.solution_of_signed_frames (V.U w) U' (rep δ).pr ((LieCharts.ofComplex e L).complexSemisimple ss) (V.r w).property.1
    hr' (V.refineAtlas.curveCompatible (hc.center_curve_compatible _)) hj' σ
    (g.value (χ₀ y)) (Pi.basisFun ℂ (Fin d)) F (m,w) b t hm V.c₁ C' h₀ h₁ hr

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
