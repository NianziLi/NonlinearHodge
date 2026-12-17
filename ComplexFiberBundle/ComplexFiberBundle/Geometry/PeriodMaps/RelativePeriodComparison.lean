import ComplexFiberBundle.Geometry.PeriodMaps.ActualHorizontalFamilies
import ComplexFiberBundle.Geometry.PeriodMaps.HorizontalLineRealization

/-! Intrinsic comparison in the relative curve family, with the prescribed
period normalization. -/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology
open scoped Manifold ContDiff unitInterval
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable {S : Type v} [TopologicalSpace S] {f : X → S}

theorem fiberGeometry (family : SmoothProjectiveCurves f) (s : S) :
    HasLocalContractions (CurveFiber f s) ∧
      ∃ c : ChartedSpace ℂ (CurveFiber f s),
        letI := c
        IsManifold 𝓘(ℂ,ℂ) ∞ (CurveFiber f s) ∧
        ∀ A : AbsoluteLine (CurveFiber f s), A.val.FlatRealization ℂ := by
  obtain ⟨c,H⟩ := FiberChart.manifold (family.localChart s) (family.compatible s s)
  let _ := c
  let _ : IsManifold 𝓘(ℂ,ℂ) ∞ (CurveFiber f s) := H
  exact ⟨chartedSpace_hasLocalContractions,c,H,fun A => A.val.realizeAbsolute ℂ A.property⟩

namespace FlatComparison

variable (C : FlatComparison.{u,v,w} f)
    (l : ∀ s, HasLocalContractions (CurveFiber f s))

/-- Fiberwise comparison to isomorphism classes of holomorphic horizontal
atlases. The transport on the right is derived from those atlases. -/
def atlas (s : S) : Q f s ≃ FlatFiber f s :=
  (C.compare s).trans (atlasEquiv (l s)).symm

theorem lift_atlas (s : S) (p : Q f s) :
    atlasEquiv (l s) (C.atlas l s p) = C.compare s p :=
  (atlasEquiv (l s)).apply_symm_apply _

def totalAtlas : (Σ s, Q f s) ≃ (Σ s, FlatFiber f s) := Equiv.sigmaCongrRight (C.atlas l)

theorem overAtlas (p : Σ s, Q f s) : (C.totalAtlas l p).1 = p.1 := rfl

theorem loop_atlas (s : S) (v : V f s) (A : AbsoluteLine (CurveFiber f s))
    (h : flatClass A = C.atlas l s (reduce v)) (p : C(I,CurveFiber f s)) (hp : p 1 = p 0) :
    value (transport A (pathClass p)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v (loop p hp)) := by
  exact C.loopTransport s v p hp (transport A)
    ((congrArg (atlasEquiv (l s)) h).trans (C.lift_atlas l s (reduce v)))

theorem atlas_unique (C' : FlatComparison.{u,v,w} f) (s : S) :
    C.atlas l s = C'.atlas l s := by
  unfold atlas
  rw [C.unique C' s]

variable {s : S} (D : ProductMark f s)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u₀ : E → ↥D.U) (P : ∀ t, Q f (u₀ t).val)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem marked_atlas :
    D.markedTransport u₀ l (fun t => C.atlas l _ (P t)) =
      fun t => C.compare s (D.quotientCoord (u₀ t) (P t)) := by
  funext t
  exact (congrArg (D.deRhamCoord (u₀ t)) (C.lift_atlas l _ (P t))).trans
    (C.markedFormula s D _ _)

theorem family_iff (hu : Continuous u₀) (B : Set E) (ho : IsOpen B) :
    D.relativeFamily u₀ (fun t => C.atlas l _ (P t)) B ↔
      ∀ x ∈ B, HolTorusAt (fun t => D.quotientCoord (u₀ t) (P t)) x := by
  rw [D.actualHolomorphic u₀ hu C.data l _ B ho,C.marked_atlas]
  exact forall_congr' fun x => forall_congr' fun _ =>
    ((hol_line (C.data s).a _ x).symm).trans (C.biholomorphic s E _ x)

theorem absolute_iff (hu : Continuous u₀) (B : Set E) (ho : IsOpen B) :
    D.absoluteFamily u₀ (fun t => C.atlas l _ (P t)) B ↔
      ∀ x ∈ B, constantAt (fun t => D.quotientCoord (u₀ t) (P t)) x := by
  rw [D.actualHorizontal u₀ hu C.data l _ B ho]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  have e : D.markedTransport u₀ l (fun t => C.atlas l _ (P t)) =
      fun t => D.deRhamCoord (u₀ t) (C.compare _ (P t)) := by
    funext t
    exact congrArg (D.deRhamCoord (u₀ t)) (C.lift_atlas l _ (P t))
  rw [e]
  exact C.flat s D E u₀ P x

end FlatComparison

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end
