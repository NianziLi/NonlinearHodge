import ComplexFiberBundle.Geometry.HodgeVariation.SignedMarkedCenter
import ComplexFiberBundle.Geometry.HodgeVariation.NativeNegativeFamily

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


variable {hc ss χ Hₛ K σ δ O i u B}
    (V : hc.SignedCenter ss χ Hₛ K σ δ O i u B)

def SignedCenter.good (w : W) :
    GoodFiber (ℂ × Coord d) (rep δ).A (c (O.label i 0).1) (hodgeGroup L) 1 :=
  ⟨V.C.c (V.xw w),V.C,V.xw w,rfl⟩

theorem SignedCenter.signed_value {w : W}
    (y : GoodFiber (ℂ × Coord d) (rep δ).A (c (O.label i 0).1) (hodgeGroup L) 1)
    (hy : y.val.val = Quot.mk _
        (⟨_,Isom.rescale_stable (a := -higgsFactor)
          (by simp [higgsFactor,Complex.I_ne_zero]) (V.r w).property⟩ :
            Subtype (stablePair (rep δ).A (c (O.label i 0).1) (hodgeGroup L) 1 (ℂ × Coord d)))) :
    hc.fixedClass ss χ Hₛ δ (O.label i 0).1 y =
    flatValue (hc.readSigned ss χ Hₛ ⟨δ,(O.label i 0).1,V.good w⟩) := by
  let h := neg_ne_zero.mpr factor_nonzero
  have ey : y = scaleGood h (ℂ × Coord d) (rep δ).A (c (O.label i 0).1)
      (hodgeGroup L) 1 (V.good w) := by
    apply Subtype.ext
    apply Subtype.ext
    change y.val.val = scaleClass h (V.C.c (V.xw w)).val
    rw [← V.represents]
    exact hy
  rw [ey]
  rfl

variable {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}

theorem SignedCenter.same_character
    [NormedSpace ℝ W] (g : ProductGerm.FiberCoordinates D s d₀) (T₀ : W ≃L[ℝ] Coord g.n)
    (χ₀ : Coord (O.d i) → Coord g.n) (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩))
    (hu : u 0 = 0) (du : ContinuousAt u 0)
    (he : ∀ᶠ w in 𝓝 0, χ₀ (u w) = T₀ w) :
    ∀ᶠ z in 𝓝 0,
      flatValue (hc.readSigned ss χ Hₛ ⟨δ,(O.label i 0).1,V.good (T₀.symm (χ₀ z))⟩) =
        g.value (χ₀ z) := by
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu] using du.tendsto
  have hw : Tendsto (fun z => T₀.symm (χ₀ z)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,h₀,map_zero] using
      (T₀.symm.continuous.continuousAt.comp (f := χ₀) dχ).tendsto
  filter_upwards [hw.eventually V.labels,hw.eventually he,hw.eventually (ht.eventually hc₀)]
    with z h₁ h₂ h₃
  refine (h₃ ⟨(O.label i 0).1,V.good (T₀.symm (χ₀ z))⟩ h₁).symm.trans ?_
  exact congrArg g.value (h₂.trans (T₀.apply_symm_apply _))

theorem SignedCenter.negative_solution
    [NormedSpace ℝ W] (g : ProductGerm.FiberCoordinates D s d₀) (T₀ : W ≃L[ℝ] Coord g.n)
    (χ₀ : Coord (O.d i) → Coord g.n) (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩))
    (hu : u 0 = 0) (du : ContinuousAt u 0)
    (he : ∀ᶠ w in 𝓝 0, χ₀ (u w) = T₀ w) :
    let P := toModel (SmoothModel.rep δ).pr
    let A' := (rep δ).A
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ᶠ z in 𝓝 0,
      let w := T₀.symm (χ₀ z)
      ∃ (a : Connection (LieCharts.ofComplex e L) (CurveFiber f s)) (R₀ : Set P.Total)
          (f₀ : Isom.Frame A') (a₀ : κ × ℂ → ℂ → G),
          Quot.mk (Gauge (LieCharts.ofComplex e L) (CurveFiber f s)) a = g.value (χ₀ z) ∧ Isom.Reduction A' K R₀ ∧
          Isom.Interprets A' (Isom.rescale (-higgsFactor) (V.r w).val) R₀ (hodgeGroup L) 1 σ.adjoint a f₀ ∧
          (∀ i z, z ∈ (V.l.e i).target →
            A'.R (a₀ i z) ((V.U w).σ i z) ∈ R₀ ∧ ProductChart.Into (hodgeGroup L) (a₀ i) z) ∧
          (V.c₁ w).A = FramedAtlas.chernCoefficient (V.p w) (hodgeGroup L) 1 a₀ ∧
          (∀ i z, z ∈ (V.l.e i).target → ∀ h, A'.R h ((V.U w).σ i z) ∈ R₀ → ∀ v,
            (V.p w).dag i z v = adjointAt (hodgeGroup L) 1 h (σ.adjoint (adjointAt (hodgeGroup L) 1 h⁻¹ v))) := by
  intro P A' hg _ _
  filter_upwards [V.same_character g T₀ χ₀ h₀ dχ hc₀ hu du he] with z hz
  let w := T₀.symm (χ₀ z)
  obtain ⟨_,_,_,y,a,R₀,f₀,a₀,hy,hq,hdata⟩ := V.fixed w
  exact ⟨a,R₀,f₀,a₀,hq.trans ((V.signed_value y hy).trans hz),hdata⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
