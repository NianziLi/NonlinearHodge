import ComplexFiberBundle.Geometry.HodgeVariation.CTWLevelLabels
import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedCTWSlice
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
noncomputable section
open Filter Set
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

open ComplexFiberBundle.Geometry.HodgeVariation
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F Q D ν δ : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {A : Atlas P E S G ι} {B : Atlas Q D S G ν}
    {C : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z} {c : δ → OpenPartialHomeomorph S ℂ}


open JointReal RelativeJoint.Coordinates

variable {W₀ B₀ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
    [ChartedSpace SurfaceMarking.Plane S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [TopologicalSpace B₀] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    {o : SurfaceOrientation S} {g m n : ℕ}
    {b : B₀ → δ → OpenPartialHomeomorph S ℂ}
    {O : FiniteSlices (Space F (X := fun _ => S) (V := fun _ => Q) (fun _ => B) b H e)}
    {i : O.I} {N : ComplexBase B₀}
    {f : Coord (O.d i) → FixedTensor ι E Z}
    {v : W₀ → Subtype (stablePair B (b (O.label i 0).1) H e F)}
    {X : W₀ → Fiber F B (b (O.label i 0).1) H e}
    {s : W₀ → Coord (O.d i)} {χ : Coord (O.d i) → Coord n} {T₀ : W₀ ≃L[ℝ] Coord n}

local notation "π₀" => O.baseExpression i Sigma.fst N

/-- Read the fixed-curve representatives in the same normalized
configuration chart. The inverse of the character section is used
only on the central level of the projection. -/
theorem harmonic_fields_read (pr : Principal B C H) (hg : ComplexSemisimple H e)
    (hj : FramedAtlas.CurveCompatible j C) (W : FramedAtlas A j H u₀)
    (V : ∀ w, FramedAtlas B j H (v w).val)
    (hc : InCurveCharts.Regular (b (O.label i 0).1)) (hgen : HasGenus S g) (h₂ : 2 ≤ g)
    (h₀ : χ 0 = 0) (hχ : ContinuousAt χ 0)
    (hs : ∀ᶠ y in 𝓝 0, π₀ y = π₀ 0 → s (T₀.symm (χ y)) = y)
    (hY : ∀ᶠ w in 𝓝 0, O.label i (s w) = ⟨(O.label i 0).1,X w⟩)
    (hv : ∀ w, Quot.mk _ (v w) = (X w).val)
    (a : Coord (O.d i) → DirectDiffeo o) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ {g₀ : HiggsJets.GroupFrame G Z m} {Qw : W₀ → HiggsJets.Principal g₀ j Q}
      {Pw : ∀ w, HiggsData (Qw w).adjoint} {Dw : ∀ w, PrincipalJet (Qw w).adjoint}
      {c₁ : ∀ w, HitchinConnection (Pw w) (Dw w)}
      (R : HarmonicFields O i Sigma.fst N c₁ T₀ χ),
      (∀ w, (Pw w).H.a = (V w).table) →
      (let _ := R.nag; let _ := R.ns; CentralForm W f R.u.form) →
      (∀ᶠ y in 𝓝 0, R.m.α y = (MarkedAtlas.surfaceHomeo (a y)).symm ∧
        isotopyClass o (a y) = isotopyClass o (MarkedMaps.unitMark o) ∧
        CTWLabel o (markedCurveCharts (MarkedAtlas.surfaceHomeo (a y)) (b (O.label i y).1))
          A (f y) (O.label i y).2.val) → R.Read := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro g₀ Qw Pw Dw c₁ R hP hf ha
  let _ := R.nag
  let _ := R.ns
  have hw : Tendsto (fun y => T₀.symm (χ y)) (𝓝 0) (𝓝 0) := by
    have ht := T₀.symm.continuous.continuousAt.comp (f := χ) hχ
    rw [ContinuousAt,Function.comp_apply,h₀,map_zero] at ht
    exact ht
  have hl := ctw_level_labels (Y := O.label i) (X := X) (v := v) (f := f) (A := A)
    hc hgen h₂ R.m a ha π₀ hw hs hY hv
  exact marked_vertical_reading pr hg hj W V R.m R.F π₀ (fun y => T₀.symm (χ y))
    hl Pw R.u hP hf R.base_reading

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
