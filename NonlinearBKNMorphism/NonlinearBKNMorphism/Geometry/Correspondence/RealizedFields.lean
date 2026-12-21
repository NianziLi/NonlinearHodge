import NonlinearBKNMorphism.Geometry.Correspondence.RealizedProjection

/-!
# Transporting the two Higgs equations to the realized manifold

In local coordinates the tensor of the realized complex manifold
agrees with the field used to test integrability in the real atlas.
The agreements are on neighborhoods, so they also identify the Lie
brackets.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Realized

open ComplexCoordinates NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

universe u
attribute [local instance] realModel realTower
open Filter
set_option maxHeartbeats 700000

variable {S : ComplexManifold.{u}} {V X Y E : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (S.model × V) X] [IsManifold 𝓘(ℝ, S.model × V) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {P : ComplexFiberBundleOver S.model V X S.carrier Y} {I : TotalJ P}
    (C : Cover I.endomorphism E) (T : HiggsTensor P)

local notation "B" => S.model
local notation "A" => S.model × V
local notation "IB" => 𝓘(ℂ,S.model)
local notation "IC" => 𝓘(ℂ,C.realized.model)


/-- Coefficients in the preferred charts at the two centers. -/
def components (p : C.realized.carrier) (s : S.carrier)
    (b : B) (z : C.realized.model) : C.realized.model :=
  let x := (chartAt C.realized.model p).symm z
  let e := chartAt B s
  mfderiv IC IC (chartAt C.realized.model p) x
    (tensor C T x (mfderiv IB IB e.symm (e (proj C x)) b))

theorem components_eq (i : X) (s : S.carrier) (b : B) (z : E)
    (hz : z ∈ (C.atPoint i).e.target)
    (hs : P.f ((C.atPoint i).e.symm z) ∈ (chartAt B s).source) :
    components C T (C.identify i) s b z = (C.atPoint i).field (T.contraction s b) z := by
  let x := (C.atPoint i).e.symm z
  let e := chartAt B s
  have he : MDifferentiableAt IB IB e.symm (e (P.f x)) :=
    (mdifferentiable_chart (I := IB) s).mdifferentiableAt_symm (e.map_source hs)
  have dh : (mfderiv IB IB e.symm (e (P.f x)) b : B) = realD B B e.symm (e (P.f x)) b :=
    (Cover.restrict_derivative he).2 b
  change mfderiv IC IC (chartAt C.realized.model (C.identify i)) (C.identify x)
      (tensor C T (C.identify x) (mfderiv IB IB e.symm (e (P.f x)) b)) = _
  rw [dh,tensor_eq]
  exact C.chart_identify i x ((C.atPoint i).e.map_target hz) _

theorem components_germ (i : X) (s : S.carrier) (b : B) (z : E)
    (hz : z ∈ (C.atPoint i).e.target)
    (hs : P.f ((C.atPoint i).e.symm z) ∈ (chartAt B s).source) :
    (fun y : E => (components C T (C.identify i) s b y : E)) =ᶠ[𝓝 z]
      (C.atPoint i).field (T.contraction s b) := by
  have hc := P.smooth.continuous.continuousAt.comp
    ((C.atPoint i).e.symm.continuousAt hz)
  filter_upwards [(C.atPoint i).e.open_target.eventually_mem hz,
    hc.eventually ((chartAt B s).open_source.eventually_mem hs)] with y hy hy'
  exact components_eq C T i s b y hy hy'

private theorem bracket_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b c d : F → F} {z : F} (ha : a =ᶠ[𝓝 z] c) (hb : b =ᶠ[𝓝 z] d)
    (h : VectorField.lieBracket ℂ c d z = 0) : VectorField.lieBracket ℂ a b z = 0 := by
  unfold VectorField.lieBracket
  rw [ha.fderiv_eq,hb.fderiv_eq,ha.eq_of_nhds,hb.eq_of_nhds]
  exact h

variable (h : T.Integrable C)

include h in
theorem components_hol (p : C.realized.carrier) (s : S.carrier) (z : C.realized.model)
    (hz : z ∈ (chartAt C.realized.model p).target)
    (hs : proj C ((chartAt C.realized.model p).symm z) ∈ (chartAt B s).source) (b : B) :
    DifferentiableAt ℂ (components C T p s b) z := by
  obtain ⟨i,rfl⟩ := C.identify.surjective p
  exact (h.hol i s z hz hs b).congr_of_eventuallyEq (components_germ C T i s b z hz hs)

include h in
theorem components_commute (p : C.realized.carrier) (s : S.carrier) (z : C.realized.model)
    (hz : z ∈ (chartAt C.realized.model p).target)
    (hs : proj C ((chartAt C.realized.model p).symm z) ∈ (chartAt B s).source)
    (a b : B) :
    VectorField.lieBracket ℂ (components C T p s a) (components C T p s b) z = 0 := by
  obtain ⟨i,rfl⟩ := C.identify.surjective p
  have ha := components_germ C T i s a z hz hs
  have hb := components_germ C T i s b z hz hs
  exact bracket_congr ha hb (h.commute i s z hz hs a b)

end NonlinearBKNMorphism.Graphs.Realized
