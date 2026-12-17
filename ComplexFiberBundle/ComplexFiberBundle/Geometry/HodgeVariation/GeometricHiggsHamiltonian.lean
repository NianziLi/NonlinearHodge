import ComplexFiberBundle.Geometry.HodgeVariation.HiggsClassQuadratic
import ComplexFiberBundle.Geometry.HodgeVariation.DiscPointReconstruction

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

section Extension

variable {M : Type*} {r : Plots M}

/-- Ambient representative on the open domain of a geometric quotient chart. -/
def chartPull (C : GeometricChart r) (u : M → ℂ) (x : Coord C.D.dim) : ℂ :=
  if hx : x ∈ C.D.region then u (C.c ⟨x,hx⟩) else 0

theorem chartPull_val (C : GeometricChart r) (u : M → ℂ) (t : C.D.Pts) :
    chartPull C u t.val = u (C.c t) := by
  simp [chartPull,t.property]

theorem chartPull_diff (C : GeometricChart r) (u : M → ℂ) (t : C.D.Pts)
    (h : ParamAt C.D (fun y => u (C.c y)) t) :
    DifferentiableAt ℂ (chartPull C u) t.val := by
  obtain ⟨g,hg,he⟩ := h
  apply hg.self_of_nhds.congr_of_eventuallyEq
  obtain ⟨U,hu,ho,hp⟩ := _root_.mem_nhds_iff.mp he
  have hmem : t.val ∈ Subtype.val '' U := ⟨t,hp,rfl⟩
  filter_upwards [(C.openD.isOpenMap_subtype_val U ho).mem_nhds hmem] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  exact (chartPull_val C u v).trans (hu hv).symm

theorem chartPull_transition (hr : ParamStable r)
    (C B : GeometricChart r) (u : M → ℂ) (t : C.D.Pts) (s : B.D.Pts)
    (he : C.c t = B.c s)
    (hu : DifferentiableAt ℂ (chartPull B u) s.val) :
    fderiv ℂ (chartPull C u) t.val =
      (fderiv ℂ (chartPull B u) s.val).comp (fderiv ℂ (C.transition B) t.val) := by
  have hm : t.val ∈ C.overlap B := ⟨t,⟨s,he.symm⟩,rfl⟩
  have hu' : HasFDerivAt (chartPull B u) (fderiv ℂ (chartPull B u) s.val)
      (C.transition B t.val) := by
    rw [C.transition_apply B t s he]
    exact hu.hasFDerivAt
  have hd := hu'.comp _ (C.differentiableAt_transition B hr hm).hasFDerivAt
  apply HasFDerivAt.fderiv
  apply hd.congr_of_eventuallyEq
  filter_upwards [(C.open_overlap B).mem_nhds hm] with y hy
  obtain ⟨a,⟨b,hb⟩,rfl⟩ := hy
  rw [Function.comp_apply,C.transition_apply B a b hb.symm,chartPull_val,chartPull_val,hb]

end Extension

variable {j : CurveAtlas S κ}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompactSpace S] [T2Space S]

/-- The paper's Hamiltonian on the actual gauge quotient of fixed-curve stable pairs. -/
def fiberHamiltonian (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (w : Fiber F A j.e H e) : ℂ :=
  quarterIntegral ξ (fiberQuadratic (j := j) pr hc w)

variable [ConnectedSpace S]

theorem fiberHamiltonian_diff (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))
    (t : C.D.Pts) :
    DifferentiableAt ℂ (chartPull C (fiberHamiltonian pr hc ξ)) t.val := by
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  obtain ⟨i,hi⟩ := j.cover p
  let x := j.e i p
  obtain ⟨r,hr,hD⟩ := Metric.isOpen_iff.mp (j.e i).open_target x ((j.e i).map_source hi)
  obtain ⟨s,_,hw⟩ := QuadraticControl.sampling_formula j i x r hr hD
  obtain ⟨w,hw⟩ := hw ξ
  let V (l : s) : Fiber F A j.e H e → ℂ := fiberSquare pr hc (hD l.val.property)
  have hv (l : s) : DifferentiableAt ℂ (chartPull C (V l)) t.val :=
    chartPull_diff C _ t (square_on_chart pr hc (hD l.val.property) C t)
  have hs : DifferentiableAt ℂ
      (fun y => (1/4 : ℂ) * ∑ l : s, w l * chartPull C (V l) y) t.val := by
    apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_sum fun l _ => (hv l).const_mul (w l)
  apply hs.congr_of_eventuallyEq
  filter_upwards [C.openD.mem_nhds t.property] with y hy
  let v : C.D.Pts := ⟨y,hy⟩
  change chartPull C _ v.val = _ * ∑ l : s, w l * chartPull C (V l) v.val
  rw [chartPull_val]
  change (1/4 : ℂ) * functional ξ (fiberQuadratic (j := j) pr hc (C.c v)) = _
  rw [hw]
  apply congrArg ((1/4 : ℂ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [chartPull_val]
  exact congrArg (w l * ·) (squareTable_eq (j := j) pr hc (C.c v) (hD l.val.property))

theorem fiberHamiltonian_holomorphic (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))
    (t : C.D.Pts) :
    HasFDerivAt (chartPull C (fiberHamiltonian pr hc ξ))
      (fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) t.val) t.val ∧
    ∀ (B : GeometricChart (fixed F A j.e H e)) (s : B.D.Pts), C.c t = B.c s →
      fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) t.val =
        (fderiv ℂ (chartPull B (fiberHamiltonian pr hc ξ)) s.val).comp
          (fderiv ℂ (C.transition B) t.val) := by
  exact ⟨(fiberHamiltonian_diff pr hc ξ C t).hasFDerivAt,fun B s he =>
    chartPull_transition (fixed_stable F A j.e H e) C B _ t s he
      (fiberHamiltonian_diff pr hc ξ B s)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
