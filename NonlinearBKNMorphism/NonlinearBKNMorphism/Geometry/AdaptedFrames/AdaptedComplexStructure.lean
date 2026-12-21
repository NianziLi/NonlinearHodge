import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultInvolutivity
import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedFrames

/-! # Proposition 2.5 on the tangent spaces of a fibration in adapted charts -/

noncomputable section

open scoped Manifold
open NonlinearHodge.PaperGeometry

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open ComplexConnections CoverDolbeault

universe u
variable {E B V X S ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

local notation "df₀" => TangentSequence.projection (E := E) (B := B) f

/-- The actual tangent and pullback Jacobians give the frames of the
global smooth correspondence. -/
def dolbeaultFrames : RelativeFrames (X := X) (E := fun _ : X => E)
    (B := fun _ : X => B) df₀ (B × V) B V ι where
  chart := k.chart
  cover x := by
    obtain ⟨i, hi⟩ := U.covers x
    exact ⟨i, (k.source i).symm ▸ hi⟩
  tangent i x := (k.totalD i ⟨x.val, by change x.val ∈ (U.U i : Set X); rw [← k.source i]; exact x.property⟩).toLinearEquiv
  base i x := (k.baseD i ⟨x.val, by change x.val ∈ (U.U i : Set X); rw [← k.source i]; exact x.property⟩).toLinearEquiv
  project i x := k.base_block i ⟨x.val, by change x.val ∈ (U.U i : Set X); rw [← k.source i]; exact x.property⟩

/-- The inverse real chart derivative is used to test local vector fields
in the global distribution. Values off the target do not enter the test. -/
def inverseTangent (i : ι) (z : B × V) : B × V →+ TangentSpace 𝓘(ℂ,E) ((k.chart i).symm z) := by
  classical
  exact if h : z ∈ (k.chart i).target then
    (k.totalD i ⟨(k.chart i).symm z, by change (k.chart i).symm z ∈ (U.U i : Set X); rw [← k.source i]; exact (k.chart i).map_target h⟩).symm.toLinearEquiv.toLinearMap.toAddMonoidHom
  else 0

/-- Integrability of the smooth quotient operator means bracket closure
of its inverse-image distribution in every adapted chart. -/
def OperatorIntegrable (d : (x : X) → DolbeaultOperator (df₀ x)) : Prop :=
  ∀ i, ChartInvolutive (k.chart i).target (k.chart i).symm (k.inverseTangent i)
    (fun x => (LinearMap.range (d x).val).comap (quotientProjection (df₀ x)))

/-- Integrability of the smooth (1,0) tangent subbundle, checked with the
complex extension of the actual real Lie bracket in each chart. -/
def StructureIntegrable (W : (x : X) → CompatibleSpace (df₀ x)) : Prop :=
  ∀ i, ChartInvolutive (k.chart i).target (k.chart i).symm (k.inverseTangent i)
    (fun x => conjugateSpace (W x).anti)

theorem smoothStructure_integrable_iff
    (d : {d : (x : X) → DolbeaultOperator (df₀ x) // k.dolbeaultFrames.OperatorSmooth d}) :
    k.StructureIntegrable (k.dolbeaultFrames.smoothDolbeaultEquiv d).val ↔
      k.OperatorIntegrable d.val := by
  apply forall_congr'
  intro i
  exact integrable_iff_operator (k.chart i).target (k.chart i).symm (k.inverseTangent i)
    k.dolbeaultFrames.surjective d.val

set_option maxHeartbeats 900000 in
/-- The smooth correspondence restricts to integrable structures. The
passage from an involutive distribution to new complex manifold charts is
the separate Newlander–Nirenberg theorem. -/
def integrableDolbeaultEquiv :
    {d : {d // k.dolbeaultFrames.OperatorSmooth d} // k.OperatorIntegrable d.val} ≃
    {W : {W // k.dolbeaultFrames.SpaceSmooth W} // k.StructureIntegrable W.val} :=
  Equiv.subtypeEquiv k.dolbeaultFrames.smoothDolbeaultEquiv
    (fun d => (k.smoothStructure_integrable_iff d).symm)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
