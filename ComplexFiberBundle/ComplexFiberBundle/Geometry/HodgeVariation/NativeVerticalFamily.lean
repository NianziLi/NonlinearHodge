import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCenterCurve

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

def NativeConnections {W : Type*} [NormedAddCommGroup W] {m : ℕ}
    (K : Subgroup G) (σ : Cartan L K) (δ : bundleLabels A genus L s ss)
    (O : FiniteSlices (Representatives.ambient ((LieCharts.ofComplex e L).complexSemisimple ss)
      c (toModel (SmoothModel.rep δ).pr)))
    (i : O.I) (u : W → Coord (O.d i)) (B : Module.Basis (Fin m) ℂ (Coord d)) : Prop :=
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let P := toModel (SmoothModel.rep δ).pr
    let j := hc.centerCurve (O.label i 0).1
    let χ' := hc.fixedClass ss χ Hₛ δ (O.label i 0).1
    let A' := (rep δ).A
    let pr := (rep δ).pr
    ∃ (C : GeometricChart (Marked.fixed (ℂ × Coord d) A' j.e (hodgeGroup L) 1)) (x : C.D.Pts)
      (l : CurveAtlas (CurveFiber f s) (κ × ℂ)) (xw : W → C.D.Pts)
      (r : W → Subtype (stablePair A' j.e (hodgeGroup L) 1 (ℂ × Coord d))),
      C.c x = (O.label i 0).2 ∧ Refines j l Prod.fst ∧ xw 0 = x ∧ Tendsto xw (𝓝 0) (𝓝 x) ∧
      (∀ᶠ w in 𝓝 0, O.label i (u w) = ⟨(O.label i 0).1,C.c (xw w)⟩) ∧
      (∀ w, Quot.mk _ (r w) = (C.c (xw w)).val) ∧
      ∃ U : ∀ w, FramedAtlas A' l (hodgeGroup L) (r w).val,
    let _ : LieRing (Coord (LieCharts.ofComplex e L).dim) := hg.chartRing
    let _ : LieAlgebra ℂ (Coord (LieCharts.ofComplex e L).dim) := hg.chartAlgebra
    let Q := fun w => (U w).asPrincipal pr hg B
    ∃ (p : ∀ w, HiggsData (Q w).adjoint) (J : ∀ w, PrincipalJet (Q w).adjoint)
      (c : ∀ w, HitchinConnection (p w) (J w)),
      ∀ w, (p w).H.a = (U w).table ∧ (J w).delta = (U w).principalDelta pr 1 ∧
        (∀ s : Sec (Q w).adjoint, gaugeD (p w) s = 0 → s = 0) ∧
        ∃ (y : GoodFiber (ℂ × Coord d) A' j.e (hodgeGroup L) 1) (a : Connection (LieCharts.ofComplex e L) (CurveFiber f s)) (R₀ : Set P.Total)
          (f₀ : Isom.Frame A') (g : κ × ℂ → ℂ → G),
          y.val.val = Quot.mk _
            (⟨_,Isom.rescale_stable (a := higgsFactor)
              (by simp [higgsFactor,Complex.I_ne_zero]) (r w).property⟩ :
                Subtype (stablePair A' j.e (hodgeGroup L) 1 (ℂ × Coord d))) ∧
          Quot.mk (Gauge (LieCharts.ofComplex e L) (CurveFiber f s)) a = χ' y ∧ Isom.Reduction A' K R₀ ∧
          Isom.Interprets A' (Isom.rescale higgsFactor (r w).val) R₀ (hodgeGroup L) 1 σ.adjoint a f₀ ∧
          (∀ i z, z ∈ (l.e i).target →
            A'.R (g i z) ((U w).σ i z) ∈ R₀ ∧ ProductChart.Into (hodgeGroup L) (g i) z) ∧
          (c w).A = FramedAtlas.chernCoefficient (p w) (hodgeGroup L) 1 g ∧
          (∀ i z, z ∈ (l.e i).target → ∀ h, A'.R h ((U w).σ i z) ∈ R₀ → ∀ v,
            (p w).dag i z v = adjointAt (hodgeGroup L) 1 h (σ.adjoint (adjointAt (hodgeGroup L) 1 h⁻¹ v)))

/-- On the actual marked central fiber, realize every vertical
parameter by the normalized class reading and the corresponding
Hitchin connection in a common system of frames. -/
theorem native_vertical_family {W : Type*} [NormedAddCommGroup W] {m : ℕ}
    (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (δ : bundleLabels A genus L s ss) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let P := toModel (SmoothModel.rep δ).pr
    ∀ (O : FiniteSlices (Representatives.ambient hg c P)) (i : O.I),
      Representatives.CenterCharts.{_,_,_,uE,u,w,0} hg c P O R.T →
      O.label i 0 ∈ range (Representatives.forget hg c P) →
      ∀ u : W → Coord (O.d i), u 0 = 0 → ContinuousAt u 0 →
      (∀ᶠ w in 𝓝 0, O.baseExpression i Sigma.fst R.T (u w) = O.baseExpression i Sigma.fst R.T 0) →
      ∀ B : Module.Basis (Fin m) ℂ (Coord d),
    hc.NativeConnections ss χ Hₛ K σ δ O i u B := by
  intro top hg P O i h h₀ u hu hd hπ B
  let _ : NormedAddCommGroup (ℂ × Coord d) := inferInstance
  let _ : NormedSpace ℂ (ℂ × Coord d) := inferInstance
  let _ : CompleteSpace (ℂ × Coord d) := inferInstance
  unfold NativeConnections
  intro _ _ j χ' A' pr
  let _ := charts A (Common.fiber_nonempty genus) s
  let _ : T2Space (CurveFiber f s) := (centerHomeo (A.localChart s)).isEmbedding.t2Space
  let _ : CompactSpace (CurveFiber f s) := (compact_regular A s).1
  let _ : LocallyPathConnectedSpace (CurveFiber f s) := ChartedSpace.locallyPathConnectedSpace ℂ _
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let _ : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  have hp := Representatives.marked_base hg c P O h i
  have hF := FramedAtlas.vertical_character_family (A := A') (F := ℂ × Coord (LieCharts.ofComplex e L).dim)
    (L := L) (b := c) (O := O) (i := i)
    hp h.localFamilies h₀ u hu hd hπ j.cover j.compatible pr (hc.center_curve_compatible _)
    σ ss B χ' (hc.fixedClass_reads ss χ Hₛ K σ hh ht δ _)
  exact hF

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
