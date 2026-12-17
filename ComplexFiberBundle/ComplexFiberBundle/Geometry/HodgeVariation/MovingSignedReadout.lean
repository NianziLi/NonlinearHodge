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
local notation "B₀" => (Pi.basisFun ℂ (Fin d))

include hh ht in
theorem moving_signed_reads
    (h : let _ := R.top
       Representatives.CenterCharts.{_,_,_,uE,u,w,0}
        ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)
    (h₀ : O.label i 0 ∈ range (Representatives.forget
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
    (g : ProductGerm.FiberCoordinates D s d₀)
    (χ₀ : Coord (O.d i) → Coord g.n)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) :
    ∀ᶠ z in 𝓝 0,
      Isom.reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
        (scaleClass (neg_ne_zero.mpr factor_nonzero) (O.label i z).2.val)
        (g.value (χ₀ z)) := by
  let _ := R.top
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let P := toModel (SmoothModel.rep δ).pr
  let F := Representatives.forget hg c P
  let W := (O.w i) ⁻¹' range F
  have hW : IsOpen W := (Representatives.marked_charts hg c P O h).op _ _ (O.uniformizer i)
  have ho := (O.op i).isOpenEmbedding_subtypeVal.isOpenMap W hW
  have hh₀ : (0 : Coord (O.d i)) ∈ Subtype.val '' W := ⟨O.center i,h₀,rfl⟩
  filter_upwards [ho.mem_nhds hh₀,hc₀] with z hz hz'
  obtain ⟨z',⟨y,hy⟩,rfl⟩ := hz
  have he : O.label i z'.val = F y := hy.symm
  rw [hz' y he,he]
  exact hc.fixedClass_reads ss χ Hₛ K σ hh ht δ y.1
    (scaleGood (neg_ne_zero.mpr factor_nonzero) (ℂ × Coord d)
      (rep δ).A (c y.1) (hodgeGroup L) 1 y.2)

include hh ht in
theorem moving_signed_class
    (h : let _ := R.top
       Representatives.CenterCharts.{_,_,_,uE,u,w,0}
        ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)
    (h₀ : O.label i 0 ∈ range (Representatives.forget
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
    (g : ProductGerm.FiberCoordinates D s d₀)
    (χ₀ : Coord (O.d i) → Coord g.n)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) :
    ∀ᶠ z in 𝓝 0,
      ∀ v : Subtype (stablePair (rep δ).A (c (O.label i z).1)
          (hodgeGroup L) 1 (ℂ × Coord d)), Quot.mk _ v = (O.label i z).2.val →
      ClassReading (rep δ).A (Isom.rescale (-higgsFactor) v.val)
        (hodgeGroup L) 1 σ.adjoint K (LieCharts.ofComplex e L) (g.value (χ₀ z)) := by
  filter_upwards [hc.moving_signed_reads ss χ Hₛ K σ hh ht δ O i h h₀ g χ₀ hc₀]
    with z hz
  intro v hv
  rw [← hv] at hz
  exact hz


include hh ht in
theorem common_signed_connection
    (h : let _ := R.top
       Representatives.CenterCharts.{_,_,_,uE,u,w,0}
        ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)
    (h₀ : O.label i 0 ∈ range (Representatives.forget
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
    (g : ProductGerm.FiberCoordinates D s d₀)
    (χ₀ : Coord (O.d i) → Coord g.n)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩))
    (hχ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i)) (hu : u 0 = 0) (du : ContinuousAt u 0)
    (he : ∀ᶠ w in 𝓝 0, χ₀ (u w) = euclideanFiber g.n w)
    (V : hc.SignedCenter ss χ Hₛ K σ δ O i u (Pi.basisFun ℂ (Fin d))) :
    let P := toModel (SmoothModel.rep δ).pr
    let A' := (rep δ).A
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ᶠ z in 𝓝 0,
      let w := (euclideanFiber g.n).symm (χ₀ z)
      ∃ (a : Connection (LieCharts.ofComplex e L) (CurveFiber f s)) (R₀ : Set P.Total)
          (f₀ : Isom.Frame A') (a₀ : κ × ℂ → ℂ → G),
          Quot.mk (Gauge (LieCharts.ofComplex e L) (CurveFiber f s)) a = g.value (χ₀ z) ∧
          (∀ v : Subtype (stablePair A' (c (O.label i z).1) (hodgeGroup L) 1 (ℂ × Coord d)),
            Quot.mk _ v = (O.label i z).2.val → ReadsFlat A' (Isom.rescale (-higgsFactor) v.val)
              (hodgeGroup L) 1 σ.adjoint K a) ∧
          Isom.Reduction A' K R₀ ∧
          Isom.Interprets A' (Isom.rescale (-higgsFactor) (V.r w).val) R₀ (hodgeGroup L) 1 σ.adjoint a f₀ ∧
          (∀ i z, z ∈ (V.l.e i).target →
            A'.R (a₀ i z) ((V.U w).σ i z) ∈ R₀ ∧ ProductChart.Into (hodgeGroup L) (a₀ i) z) ∧
          (V.c₁ w).A = FramedAtlas.chernCoefficient (V.p w) (hodgeGroup L) 1 a₀ ∧
          (∀ i z, z ∈ (V.l.e i).target → ∀ h, A'.R h ((V.U w).σ i z) ∈ R₀ → ∀ v,
            (V.p w).dag i z v = adjointAt (hodgeGroup L) 1 h (σ.adjoint (adjointAt (hodgeGroup L) 1 h⁻¹ v))) := by
  intro P A' hg _ _
  filter_upwards [hc.moving_signed_class ss χ Hₛ K σ hh ht δ O i h h₀ g χ₀ hc₀,
    V.negative_solution g (euclideanFiber g.n) χ₀ hχ dχ hc₀ hu du he] with z hz hz'
  obtain ⟨a,R₀,f₀,a₀,ha,hs⟩ := hz'
  refine ⟨a,R₀,f₀,a₀,ha,?_,hs⟩
  intro v hv
  have hR := hz v hv
  rw [← ha] at hR
  exact hR

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
