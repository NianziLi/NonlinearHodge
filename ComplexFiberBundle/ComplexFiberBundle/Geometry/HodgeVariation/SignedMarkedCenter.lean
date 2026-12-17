import ComplexFiberBundle.Geometry.HodgeVariation.NegativeNativeData
import ComplexFiberBundle.Geometry.HodgeVariation.SemisimpleRelativeTwist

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

universe u v w uE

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

variable {W : Type*} [NormedAddCommGroup W] {m : ℕ}
    (K : Subgroup G) (σ : Cartan L K) (δ : bundleLabels A genus L s ss)
    (O : FiniteSlices (Representatives.ambient ((LieCharts.ofComplex e L).complexSemisimple ss)
      c (toModel (SmoothModel.rep δ).pr)))
    (i : O.I) (u : W → Coord (O.d i)) (B : Module.Basis (Fin m) ℂ (Coord d))

local notation "Λ₀" => LieCharts.ofComplex e L


/-- The fixed representatives are chosen once on the actual level
chart. Their harmonic reduction reads the negative flat class. -/
structure SignedCenter where
  C : GeometricChart (Marked.fixed (ℂ × Coord d) (rep δ).A ((hc.centerCurve (O.label i 0).1)).e (hodgeGroup L) 1)
  x : C.D.Pts
  l : CurveAtlas (CurveFiber f s) (κ × ℂ)
  xw : W → C.D.Pts
  r : W → Subtype (stablePair (rep δ).A ((hc.centerCurve (O.label i 0).1)).e (hodgeGroup L) 1 (ℂ × Coord d))
  center : C.c x = (O.label i 0).2
  refineAtlas : Refines (hc.centerCurve (O.label i 0).1) l Prod.fst
  zero : xw 0 = x
  tends : Tendsto xw (𝓝 0) (𝓝 x)
  labels : ∀ᶠ w in 𝓝 0, O.label i (u w) = ⟨(O.label i 0).1,C.c (xw w)⟩
  represents : ∀ w, Quot.mk _ (r w) = (C.c (xw w)).val
  U : ∀ w, FramedAtlas (rep δ).A l (hodgeGroup L) (r w).val
  p :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ w, HiggsData ((U w).asPrincipal (rep δ).pr hg B).adjoint
  J :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ w, PrincipalJet ((U w).asPrincipal (rep δ).pr hg B).adjoint
  c₁ :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ w, HitchinConnection (p w) (J w)
  fixed :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    let P := toModel (SmoothModel.rep δ).pr
    let j := hc.centerCurve (O.label i 0).1
    let χ' := hc.fixedClass ss χ Hₛ δ (O.label i 0).1
    let A' := (rep δ).A
    let pr := (rep δ).pr
    let Q := fun w => (U w).asPrincipal pr hg B
    ∀ w, (p w).H.a = (U w).table ∧ (J w).delta = (U w).principalDelta pr 1 ∧
        (∀ s : Sec (Q w).adjoint, gaugeD (p w) s = 0 → s = 0) ∧
        ∃ (y : GoodFiber (ℂ × Coord d) A' j.e (hodgeGroup L) 1) (a : Connection (LieCharts.ofComplex e L) (CurveFiber f s)) (R₀ : Set P.Total)
          (f₀ : Isom.Frame A') (g : κ × ℂ → ℂ → G),
          y.val.val = Quot.mk _
            (⟨_,Isom.rescale_stable (a := -higgsFactor)
              (by simp [higgsFactor,Complex.I_ne_zero]) (r w).property⟩ :
                Subtype (stablePair A' j.e (hodgeGroup L) 1 (ℂ × Coord d))) ∧
          Quot.mk (Gauge (LieCharts.ofComplex e L) (CurveFiber f s)) a = χ' y ∧ Isom.Reduction A' K R₀ ∧
          Isom.Interprets A' (Isom.rescale (-higgsFactor) (r w).val) R₀ (hodgeGroup L) 1 σ.adjoint a f₀ ∧
          (∀ i z, z ∈ (l.e i).target →
            A'.R (g i z) ((U w).σ i z) ∈ R₀ ∧ ProductChart.Into (hodgeGroup L) (g i) z) ∧
          (c₁ w).A = FramedAtlas.chernCoefficient (p w) (hodgeGroup L) 1 g ∧
          (∀ i z, z ∈ (l.e i).target → ∀ h, A'.R h ((U w).σ i z) ∈ R₀ → ∀ v,
            (p w).dag i z v = adjointAt (hodgeGroup L) 1 h (σ.adjoint (adjointAt (hodgeGroup L) 1 h⁻¹ v)))


theorem signed_center (h : hc.NativeNegativeConnections ss χ Hₛ K σ δ O i u B) :
    Nonempty (hc.SignedCenter ss χ Hₛ K σ δ O i u B) := by
  obtain ⟨C,x,l,xw,r,hx,hl,h₀,ht,hq,hr,U,p,J,c₁,hw⟩ := h
  exact ⟨⟨C,x,l,xw,r,hx,hl,h₀,ht,hq,hr,U,p,J,c₁,hw⟩⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
