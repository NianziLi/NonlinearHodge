import ComplexFiberBundle.Geometry.HodgeVariation.OriginalHarmonicSlices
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

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

variable (M : MovingLabel (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=g) χ₀)

/-- Geometric inputs of the normalized simultaneous slice in the
selected fixed and moving frames. Only the local lift of the compact
reduction must vary smoothly. No smooth dependence of the chosen
fixed-fiber representatives or the lifts is imposed. -/
def MovingLabel.SmoothSlice : Prop :=
    let _ := R.top
    let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
    let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
    let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∃ config : RawCoordinates.{uE,_,_,_,_,_,_,_,_,_}
      O i Sigma.fst R.T V.c₁ (euclideanFiber g.n) χ₀,
      let _ := config.nag
      let _ := config.ns
      ∃ cs : ChartedSpace SurfaceMarking.Plane (CurveFiber f s),
      let _ := cs
      ∃ (o : SurfaceOrientation (CurveFiber f s)) (a : Coord (O.d i) → DirectDiffeo o)
        (v : Coord (O.d i) → FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d)),
        CentralForm (V.U 0) v config.u.form ∧
        (∀ᶠ y in 𝓝 0, config.m.α y = (surfaceHomeo (a y)).symm ∧
          isotopyClass o (a y) = isotopyClass o (MarkedMaps.unitMark o) ∧
          CTWLabel o (markedCurveCharts (surfaceHomeo (a y)) (c (O.label i y).1))
            (rep δ).A (v y) (O.label i y).2.val) ∧
        (∀ᶠ y in 𝓝 0, fixedPair (rep δ).A (hodgeGroup L) 1 (ℂ × Coord d) (v y)) ∧
        (∀ l q, q ∈ ((rep δ).A.c l).target → ContDiffAt ℝ ∞
          (fun p : Coord (O.d i) × ((Fin 2 → ℝ) × Coord d) => (v p.1).Φ l p.2) (0,q)) ∧
        BeltramiRatios config.F (O.baseExpression i Sigma.fst R.T) (fun y => hc.centerCurve (O.label i y).1) ∧
        ∃ (T : ∀ y, M.Choices χ₀ y) (lift : Coord (O.d i) → (rep δ).Total ≃ₜ (rep δ).Total), (∀ᶠ y in 𝓝 0,
          (∀ p, (rep δ).A.π (lift y p) = surfaceHomeo (a y) ((rep δ).A.π p)) ∧
          (∀ p g, lift y ((rep δ).A.R g p) = (rep δ).A.R g (lift y p)) ∧
          Isom.tensor (rep δ).A (rep δ).A (v y) (M.r y).val (lift y) ∧
          Isom.tensor (rep δ).A (rep δ).A (M.r y).val (v y) (lift y).symm) ∧
        ∀ k z, z ∈ (V.l.e k).target → ∃ h : Coord (O.d i) × ℂ → G,
          ProductChart.Into (hodgeGroup L) h (0,z) ∧
          ∀ᶠ p in 𝓝 (0,z), lift p.1 ((rep δ).A.R (h p) ((V.U 0).σ k p.2)) ∈ (T p.1).val

theorem MovingLabel.SmoothSlice.actual
    (h : MovingLabel.SmoothSlice.{u,v,w,uE,uO} (g:=g) V χ₀ M) :
    MovingLabel.ActualSlice.{u,v,w,uE,uO} (g:=g) V χ₀ M := by
  let _ := R.top
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  obtain ⟨config,cs,o,a,v,hf,ha,hu',hΦ,hβ,T,lift,hl,hK⟩ := h
  let _ := cs
  let _ := config.nag
  let _ := config.ns
  exact ⟨config,cs,o,a,v,hf,ha,hu',fun l q hq => (hΦ l q hq).of_le (by simp),hβ,T,lift,hl,hK⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end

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
    (O : FiniteSlices.{uO,_} (Representatives.ambient
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    (h : let _ := R.top
      Representatives.CenterCharts.{_,_,_,uE,u,w,0}
        ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)


/-- Inputs of the normalized CTW chart on the original smooth locus.
The character used below is the signed character of the actual label.
The auxiliary reading is supplied by the fixed-curve correspondence. -/
def SmoothSlices : Prop :=
  hc.ChartConditions ss χ Hₛ K σ hh ht δ O h
    (fun i {_ _} g _ V χ₀ => ∀ hq : ∀ᶠ z in 𝓝 0,
        ∀ v : Subtype (stablePair (rep δ).A (c (O.label i z).1)
          (hodgeGroup L) 1 (ℂ × Coord d)), Quot.mk _ v = (O.label i z).2.val →
        ClassReading (rep δ).A (Isom.rescale (-higgsFactor) v.val)
          (hodgeGroup L) 1 σ.adjoint K (LieCharts.ofComplex e L) (g.value (χ₀ z)),
      MovingLabel.SmoothSlice.{u,v,w,uE,uO} (g:=g) V χ₀
        (Classical.choice (moving_label (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=g) χ₀ hq)))

theorem smooth_original_slices
    (hs : hc.SmoothSlices ss χ Hₛ K σ hh ht δ O h) :
    hc.OriginalSlices ss χ Hₛ K σ hh ht δ O h := by
  let _ := R.top
  intro i D d₀ g χ₀ u π₀ T₀ htan hmem h₀ dχ hc₀ hu du he hi hq
  exact MovingLabel.SmoothSlice.actual _ _ _ (hs i g χ₀ u htan hmem h₀ dχ hc₀ hu du he hi hq)

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end

