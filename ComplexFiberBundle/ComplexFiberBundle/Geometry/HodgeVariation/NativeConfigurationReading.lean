import ComplexFiberBundle.Geometry.HodgeVariation.NativeVerticalFamily
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedConfigurationReading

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

universe u v w uE uO u₁ u₂ u₃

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

/-- Read the marked representatives in the actual normalized family. -/
def NativeReading {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {m n : ℕ}
    [ChartedSpace SurfaceMarking.Plane (CurveFiber f s)]
    [T2Space (CurveFiber f s)] [CompactSpace (CurveFiber f s)] [ConnectedSpace (CurveFiber f s)]
    (δ : bundleLabels A genus L s ss) : Prop :=
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let P := toModel (SmoothModel.rep δ).pr
    ∀ (O : FiniteSlices.{uO,u} (Representatives.ambient hg c P)) (i : O.I)
      (u : W → Coord (O.d i)) (T₀ : W ≃L[ℝ] Coord n) (χ₀ : Coord (O.d i) → Coord n),
      χ₀ 0 = 0 → ContinuousAt χ₀ 0 →
      (∀ᶠ y in 𝓝 0, O.baseExpression i Sigma.fst R.T y = O.baseExpression i Sigma.fst R.T 0 →
        u (T₀.symm (χ₀ y)) = y) →
    let j := hc.centerCurve (O.label i 0).1
    let A' := (rep δ).A
    let pr := (rep δ).pr
    ∀ (B : Module.Basis (Fin m) ℂ (Coord d)) (l : CurveAtlas (CurveFiber f s) (κ × ℂ)),
      Refines j l Prod.fst →
      ∀ (xw : W → Marked.Fiber (ℂ × Coord d) A' j.e (hodgeGroup L) 1)
        (r : W → Subtype (stablePair A' j.e (hodgeGroup L) 1 (ℂ × Coord d))),
      (∀ᶠ w in 𝓝 0, O.label i (u w) = ⟨(O.label i 0).1,xw w⟩) →
      (∀ w, Quot.mk _ (r w) = (xw w).val) →
      ∀ U : ∀ w, FramedAtlas A' l (hodgeGroup L) (r w).val,
    let _ : LieRing (Coord (LieCharts.ofComplex e L).dim) := hg.chartRing
    let _ : LieAlgebra ℂ (Coord (LieCharts.ofComplex e L).dim) := hg.chartAlgebra
    let Q := fun w => (U w).asPrincipal pr hg B
    ∀ (p : ∀ w, HiggsData (Q w).adjoint) (J : ∀ w, PrincipalJet (Q w).adjoint)
      (c₁ : ∀ w, HitchinConnection (p w) (J w)),
      (∀ w, (p w).H.a = (U w).table) →
      ∀ {P₀ : Type u₁} {E₀ : Type u₂} {ι : Type u₃} [TopologicalSpace P₀] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
        {A₀ : Atlas P₀ E₀ (CurveFiber f s) G ι} {v₀ : FixedTensor ι E₀ (Coord d)}
        {v : Coord (O.d i) → FixedTensor ι E₀ (Coord d)}
        (W₀ : FramedAtlas A₀ l (hodgeGroup L) v₀)
        (config : HarmonicFields.{uE,_,_,_,_,_,_,_,_,_} O i Sigma.fst R.T c₁ T₀ χ₀)
        {o : SurfaceOrientation (CurveFiber f s)}
        (a : Coord (O.d i) → DirectDiffeo o),
      (let _ := config.nag; let _ := config.ns; CentralForm W₀ v config.u.form) →
      (∀ᶠ y in 𝓝 0, config.m.α y = (surfaceHomeo (a y)).symm ∧
        isotopyClass o (a y) = isotopyClass o (MarkedMaps.unitMark o) ∧
        CTWLabel o (markedCurveCharts (surfaceHomeo (a y)) (c (O.label i y).1))
          A₀ (v y) (O.label i y).2.val) → config.Read

theorem native_configuration_reading {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {m n : ℕ}
    [ChartedSpace SurfaceMarking.Plane (CurveFiber f s)]
    [T2Space (CurveFiber f s)] [CompactSpace (CurveFiber f s)] [ConnectedSpace (CurveFiber f s)]
    (δ : bundleLabels A genus L s ss) :
    NativeReading.{u,v,w,uE,uO,u₁,u₂,u₃,_} hc ss (W := W) (m := m) (n := n) δ := by
  unfold NativeReading
  intro top hg P O i u T₀ χ₀ h₀ hχ hs j A' pr B l hl xw r hq hr U _ _ Q p J c₁ hp P₀ E₀ ι _ _ _ A₀ v₀ v W₀
    config o a hf ha
  have hj := hl.curveCompatible (hc.center_curve_compatible (O.label i 0).1)
  have hreg := InCurveCharts.of_relative hc.marked.hol (O.label i 0).1
  exact harmonic_fields_read (O := O) (N := R.T) (i := i) (b := c) (v := r)
    (X := xw) (f := v) pr hg hj W₀ U hreg (genus s).choose_spec.2 (genus s).choose_spec.1 h₀ hχ hs hq hr a config hp hf ha

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
