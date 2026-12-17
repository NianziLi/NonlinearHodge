import ComplexFiberBundle.Geometry.HodgeVariation.GlobalEnergyExistence
import ComplexFiberBundle.Geometry.HodgeVariation.SignedFrameReading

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
    {κ : Type} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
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

/-- On the fixed marked level of a CTW slice the global energy of
the actual fiber agrees locally with the normalized fixed norm. -/
theorem SignedCenter.energy_readout
    (N : Partition V.l) (t : S) (ht : t ∈ R.N.domain)
    (hbase : (O.label i 0).1 = R.φ ⟨t,ht⟩)
    (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩))
    (hu : u 0 = 0) (du : ContinuousAt u 0)
    (he : ∀ᶠ w in 𝓝 0, χ₀ (u w) = euclideanFiber g.n w) :
    let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartRing
    let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartAlgebra
    ∀ᶠ z in 𝓝 0,
      globalEnergy genus ss K σ ((fiberCoordinate R.N L ⟨t,ht⟩).symm (g.point z)).val =
        fixedNorm N (V.p ((euclideanFiber g.n).symm z)) := by
  let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartRing
  let _ := ((LieCharts.ofComplex e L).complexSemisimple ss).chartAlgebra
  have ht₀ : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu] using du.tendsto
  have hs : Tendsto (euclideanFiber g.n).symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using ((euclideanFiber g.n).symm.continuous.continuousAt
      (x := 0)).tendsto
  have hl : Refines (hc.centerCurve (R.φ ⟨t,ht⟩)) V.l Prod.fst := hbase ▸ V.refineAtlas
  have hf := V.signed_frame (g:=g) χ₀ h₀ dχ hc₀ hu du he
  filter_upwards [hs.eventually (ht₀.eventually hf),hs.eventually he] with z h hz
  have e : χ₀ (u ((euclideanFiber g.n).symm z)) = z :=
    hz.trans ((euclideanFiber g.n).apply_symm_apply z)
  dsimp only at h
  rw [e] at h
  let w := (euclideanFiber g.n).symm z
  exact hc.global_fiber_norm ss K σ t ht (g.point z) δ V.l (V.r w).val (V.U w)
    (V.c₁ w) N hl (V.r w).property.1 h

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
