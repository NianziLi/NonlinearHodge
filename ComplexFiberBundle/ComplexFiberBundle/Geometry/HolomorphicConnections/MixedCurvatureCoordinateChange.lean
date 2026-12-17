import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeCurvature
import ComplexFiberBundle.Geometry.ComplexBundles.VerticalTangentBundle

noncomputable section

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AdaptedFrames
open NonlinearHodge.PaperGeometry.CoverDolbeault
open scoped Manifold

namespace NzLean.Foundations.Lemma220

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k) (n : C.PureConnection)

local notation "Vert" => TangentSequence.Vertical (E := E) (B := B) f

/-- Evaluate the base antiholomorphic derivative at fixed fiber coordinate.
The same vertical covector and both base vectors are expressed in the chosen chart. -/
def chartValue (i : ι) (x : U.U i) (φ : Module.Dual ℂ (Vert x.val)) (u v : B) : ℂ :=
  let z := k.chart i x.val
  let ψ := φ.comp (k.verticalChartEquiv i x).symm.toLinearEquiv.toLinearMap
  LocalDolbeault.dbar (fun s => C.gamma n i (k.baseD i x u, ψ) (s, z.2))
    z.1 (k.baseD i x v)

theorem chartValue_eq (h : C.RelativelyHolomorphic n) (i : ι) (x : U.U i)
    (φ : Module.Dual ℂ (Vert x.val)) (u v : B) :
    chartValue C n i x φ u v = φ (C.mixedCurvature n x.val v u) := by
  let ψ := φ.comp (k.verticalChartEquiv i x).symm.toLinearEquiv.toLinearMap
  have eq := C.mixedCurvature_coordinate n h i x (k.baseD i x u, ψ) (k.baseD i x v)
  erw [(k.baseD i x).symm_apply_apply] at eq
  refine eq.symm.trans ?_
  change φ ((k.verticalChartEquiv i x).symm (k.verticalChartEquiv i x
    (C.mixedCurvature n x.val v ((k.baseD i x).symm (k.baseD i x u))))) = _
  erw [(k.baseD i x).symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The order ds ∧ dbar s on pairs of split tangent vectors. -/
def chartWedge (i : ι) (x : U.U i) (φ : Module.Dual ℂ (Vert x.val)) (p q : B × B) : ℂ :=
  chartValue C n i x φ p.1 q.2 - chartValue C n i x φ q.1 p.2

/-- Lemma 2.20. The two local partial derivatives agree on the overlap after
transport to the same two input vectors and vertical covector. Their exterior
forms agree and reversing the order of the inputs changes the sign. -/
theorem lemma220 (h : C.RelativelyHolomorphic n) (i j : ι) (x : X)
    (hi : x ∈ U.U i) (hj : x ∈ U.U j) (φ : Module.Dual ℂ (Vert x)) :
    (∀ u v, chartValue C n i ⟨x,hi⟩ φ u v = chartValue C n j ⟨x,hj⟩ φ u v) ∧
    (∀ p q, chartWedge C n i ⟨x,hi⟩ φ p q = chartWedge C n j ⟨x,hj⟩ φ p q) ∧
    (∀ p q, chartWedge C n i ⟨x,hi⟩ φ p q = -chartWedge C n j ⟨x,hj⟩ φ q p) ∧
    (∀ u v, chartWedge C n i ⟨x,hi⟩ φ (0,v) (u,0) = -φ (C.mixedCurvature n x v u)) := by
  have eq (u v : B) := (chartValue_eq C n h i ⟨x,hi⟩ φ u v).trans
    (chartValue_eq C n h j ⟨x,hj⟩ φ u v).symm
  refine ⟨eq, ?_, ?_, ?_⟩
  · intro p q
    exact congrArg₂ (· - ·) (eq p.1 q.2) (eq q.1 p.2)
  · intro p q
    unfold chartWedge
    rw [eq, eq, neg_sub]
  · intro u v
    simp only [chartWedge, chartValue_eq C n h]
    erw [map_zero (C.mixedCurvature n x 0), map_zero, zero_sub]

end NzLean.Foundations.Lemma220
