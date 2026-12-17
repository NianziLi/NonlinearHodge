import ComplexFiberBundle.Geometry.HodgeVariation.MixedCoordinateChange
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeOpenChart
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts
open OrbitDefect


open DiskParametrix
open MarkedPatch

open DiskMotion
variable (hn : ∀ t, Nonempty (CurveFiber f t)) {U : Set S} (oU : IsOpen U)
  {d : ℕ} (hd : ∀ t, (openFamily A hn U oU).baseDimension t = d)
  {B : Type*} [TopologicalSpace B] {M : ComplexBase B} (τ : B → ↥U)
  {n : ℕ} {Y Q : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Q] {ι κ : Type}
  {D : CurveDisks Y ι} {P : Cover D (Coord n) κ}
  (T : P.Embeddings) (m : Q ≃ₜ Y) (φ : B → T.base)
  (k : ∀ z : B, CurveFiber f (τ z).val ≃ₜ Fiber T.projection (φ z))

def carriedChart (z : B) := markedCurveCharts
  ((k z).trans (T.marking m (φ z)).symm) (T.familyCharts m (φ z))

omit [TopologicalSpace S] [TopologicalSpace B] in
theorem carried_source (z : B) (j : κ) (x : CurveFiber f (τ z).val) :
    x ∈ (carriedChart τ T m φ k z j).source ↔
    (k z x).val ∈ (T.totalChart j).source := by
  let v := (k z).trans (T.marking m (φ z)).symm
  change (x ∈ v.toOpenPartialHomeomorph.source ∧ v x ∈ (T.familyCharts m (φ z) j).source) ↔ _
  rw [T.mark_source,T.total_mem_iff]
  change (True ∧ m (m.symm (k z x).val.2) ∈ P.U j) ↔ _
  rw [m.apply_symm_apply,true_and]

omit [TopologicalSpace S] [TopologicalSpace B] in
theorem carried_value (z : B) (j : κ) (x : CurveFiber f (τ z).val) :
    carriedChart τ T m φ k z j x = (T.totalChart j (k z x).val).2 := by
  rw [T.total_fiber]
  change T.fiberChart j (φ z) ((T.marking m (φ z)) ((T.marking m (φ z)).symm (k z x))) = _
  rw [Homeomorph.apply_symm_apply]

theorem common_restriction (hτ : ComplexBase.Hol M (Common.base A) (fun t => (τ t).val)) :
    RelativeCoordinates (X := fun b => CurveFiber f (τ b).val) M
      (fun z => Common.chart (curveCoordinates A) hn (τ z).val) := by
  let p z := Common.chart (curveCoordinates A) hn (τ z).val
  have h := (Common.relative (curveCoordinates A) hn).pullback
    (Y := fun z => CurveFiber f (τ z).val) hτ (fun z => Homeomorph.refl _)
  have he : (fun z => markedCurveCharts (Homeomorph.refl _) (p z)) = p := by
    funext z i
    change (OpenPartialHomeomorph.refl _).trans (p z i) = _
    exact OpenPartialHomeomorph.refl_trans _
  change RelativeCoordinates (X := fun z => CurveFiber f (τ z).val) M p
  rw [← he]
  exact h

theorem mixed_chart (hτ : ComplexBase.Hol M (Common.base A) (fun t => (τ t).val))
    (F : ↥(f ⁻¹' U) → T.base × Y)
    (hF : let _ := totalCharts (openFamily A hn U oU) hd
          let _ := T.totalCharts
          ∀ (z : B) (x : CurveFiber f (τ z).val),
            let y := ((openFiber f U (τ z)).symm x).val
            ContMDiffAt 𝓘(ℂ,Base d × ℂ) 𝓘(ℂ,Coord n × ℂ) 1 F y ∧
              F y = (k z x).val) (i : X) (j : κ) :
    MixedTransition (X := fun z => CurveFiber f (τ z).val) M
      (fun z => Common.chart (curveCoordinates A) hn (τ z).val i)
      (fun z => carriedChart τ T m φ k z j) := by
  let _ := totalCharts (openFamily A hn U oU) hd
  let _ := T.totalCharts
  let _ := T.total_manifold
  let C z := Common.chart (curveCoordinates A) hn (τ z).val i
  let x (p : B × ℂ) := (C p.1).symm p.2
  let r := readPoint A hn τ i
  have e (p : B × ℂ) : F (r p) = (k p.1 (x p)).val := (hF p.1 (x p)).2
  have mem (p : B × ℂ) : x p ∈ (carriedChart τ T m φ k p.1 j).source ↔
      F (r p) ∈ (T.totalChart j).source := by
    rw [e,carried_source]
  refine ⟨?_,?_⟩
  · refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hc : ContinuousAt (F ∘ r) p := ((hF p.1 (x p)).1.continuousAt).comp
      (f := r) (readPoint_cont A hn τ hτ i hp.1)
    have hj : F (r p) ∈ (T.totalChart j).source := (mem p).mp hp.2
    filter_upwards [((common_restriction A hn τ hτ).2.1 i).mem_nhds hp.1,
      hc ((T.totalChart j).open_source.mem_nhds hj)] with w hw hw'
    exact ⟨hw,(mem w).mpr hw'⟩
  · intro b z hz
    let g (q : Coord (M.dim b) × ℂ) := ((M.c b).symm q.1,q.2)
    have hr := readPoint_hol A hn oU hd τ hτ i b z hz.1 hz.2.1
    have hf := (hF (g z).1 (x (g z))).1.comp (f := r ∘ g) z hr
    have hj : F (r (g z)) ∈ (T.totalChart j).source := (mem (g z)).mp hz.2.2
    have ht : ContMDiffAt 𝓘(ℂ,Coord n × ℂ) 𝓘(ℂ,Coord n × ℂ) 1
        (T.totalChart j) (F (r (g z))) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨j,rfl⟩) hj
    apply ((contMDiffAt_iff_contDiffAt.mp (ht.comp z hf)).differentiableAt
      (by simp)).snd.congr_of_eventuallyEq
    exact Eventually.of_forall fun q =>
      (carried_value τ T m φ k (g q).1 j (x (g q))).trans
        (congrArg (fun y => (T.totalChart j y).2) (e (g q)).symm)

theorem combine_chart (hτ : ComplexBase.Hol M (Common.base A) (fun t => (τ t).val))
    (hφ : ComplexBase.Hol M (manifoldBase T.base n) φ)
    (F : ↥(f ⁻¹' U) → T.base × Y)
    (hF : let _ := totalCharts (openFamily A hn U oU) hd
          let _ := T.totalCharts
          ∀ (z : B) (x : CurveFiber f (τ z).val),
            let y := ((openFiber f U (τ z)).symm x).val
            ContMDiffAt 𝓘(ℂ,Base d × ℂ) 𝓘(ℂ,Coord n × ℂ) 1 F y ∧
              F y = (k z x).val) :
    RelativeCoordinates (X := fun z => CurveFiber f (τ z).val) M (fun z =>
      Sum.elim (Common.chart (curveCoordinates A) hn (τ z).val)
        (carriedChart τ T m φ k z)) := by
  have ht := (T.relative m).pullback (Y := fun z => CurveFiber f (τ z).val) hφ
    (fun z => (k z).trans (T.marking m (φ z)).symm)
  exact (common_restriction A hn τ hτ).union ht (mixed_chart A hn oU hd τ T m φ k hτ F hF)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
