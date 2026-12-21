import NonlinearBKNMorphism.Geometry.Linearization.HiggsCoefficient
import NonlinearBKNMorphism.Geometry.Linearization.HiggsOverlap
import NonlinearBKNMorphism.Geometry.Graphs.HiggsChange

/-!
# Linearization from the intrinsic Higgs identities

The atlas here is constructed from a complex atlas realizing the
Dolbeault splitting. The complex field is holomorphic in the total
space. Restricting its derivative to a pure fiber direction identifies
the total bracket with the bracket used in the linearization. Thus no
vertical coefficient, canonical chart, or overlap lift is supplied
separately.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.BaseCover
open ComplexCoordinates Linearization Linearization.Curved

set_option maxHeartbeats 800000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w}
  {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {D : QuotientDbar P} {θ : AlmostHiggsField P}
  (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


variable (i : X) (hθ : (realHiggs P θ).Integrable C.toCover)

include hθ in
theorem holomorphic {y : B × V} (hy : y ∈ (C.atPoint i).e.target) :
    ContDiffAt ℂ 2 (C.higgsCoeff hC i θ) y := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let _ := FiniteDimensional.completeSpace ℂ V
  have h : ContDiffOn ℂ ∞ (C.higgsCoeff hC i θ) (C.atPoint i).e.target := by
    apply contDiffOn_clm_apply.mpr
    intro b
    apply MultiComplexRegularity.differentiableOn_contDiffOn_complex (C.atPoint i).e.open_target
    intro p hp
    have d := hθ.hol i (P.f i) p hp
      (C.projects i _ ((C.atPoint i).e.map_target hp)).1 b
    refine (d.snd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(C.atPoint i).e.open_target.eventually_mem hp] with t ht
    exact congrArg Prod.snd (C.field_eq (θ := θ) hC i ht b).symm
  exact (h.contDiffAt ((C.atPoint i).e.open_target.mem_nhds hy)).of_le (by simp)

include hθ in
theorem commute {t : B} {z : V} (hy : (t,z) ∈ (C.atPoint i).e.target) (b d : B) :
    fieldBracket (fun a => C.higgsCoeff hC i θ (t,a) b)
      (fun a => C.higgsCoeff hC i θ (t,a) d) z = 0 := by
  let F := fun b => (C.atPoint i).field ((realHiggs P θ).contraction (P.f i) b)
  let T := fun b a => C.higgsCoeff hC i θ (t,a) b
  let r := fun a : V => (t,a)
  let q := ContinuousLinearMap.snd ℂ B V
  have hr := (hasFDerivAt_const (𝕜 := ℂ) t z).prodMk (hasFDerivAt_id z)
  change HasFDerivAt r _ z at hr
  have hs := (C.projects i _ ((C.atPoint i).e.map_target hy)).1
  have eq (b d : B) :
      fderiv ℂ (T d) z (T b z) = (fderiv ℂ (F d) (t,z) (F b (t,z))).2 := by
    have hd : DifferentiableAt ℂ (F d) (r z) := hθ.hol i (P.f i) _ hy hs d
    have he : T d =ᶠ[𝓝 z] q ∘ F d ∘ r := by
      filter_upwards [hr.continuousAt.eventually
        ((C.atPoint i).e.open_target.eventually_mem hy)] with a ha
      exact congrArg Prod.snd (C.field_eq (θ := θ) hC i ha d).symm
    have e : F b (t,z) = (0,T b z) := C.field_eq hC i hy b
    rw [e,he.fderiv_eq,fderiv_comp z q.differentiableAt
      (hd.comp z hr.differentiableAt),q.fderiv,
      fderiv_comp z hd hr.differentiableAt,hr.fderiv]
    rfl
  change fderiv ℂ (T d) z (T b z) - fderiv ℂ (T b) z (T d z) = 0
  rw [eq,eq]
  exact congrArg Prod.snd (hθ.commute i (P.f i) _ hy hs b d)

/-- The ordinary atlas of the pullback Higgs bundle from the actual
Dolbeault splitting and its integrable Higgs tensor. -/
def higgsCharts (u : SmoothSection B V P.f) (hθ : (realHiggs P θ).Integrable C.toCover) :
    HiggsCharts P u D θ X V :=
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let c := C.product hC
  { dom := fun i => (c i).domain u
    cover := fun s => ⟨u.map s,C.mem _⟩
    coord := fun i => (c i).d
    e := fun i => (c i).d.symm
    g := fun i => (c i).g
    k := fun i => (c i).c.symm
    open_dom := fun i => (c i).isOpen_domain u
    chart := fun i _ hs =>
      ((c i).base_hol ((c i).in_base hs)).mdifferentiableAt two_ne_zero
    inverse_chart := fun i _ hs => ((c i).inv_hol
      ((c i).d.map_source ((c i).in_base hs))).mdifferentiableAt two_ne_zero
    inverse := fun i _ hs => (c i).d.left_inv ((c i).in_base hs)
    chart_near := fun i _ hs => (c i).graph_near hs
    right_inv := by
      intro i s hs
      filter_upwards [(c i).c.open_target.eventually_mem ((c i).in_target hs)] with y hy
      exact ⟨(c i).projection hy,congrArg Prod.snd ((c i).c.right_inv hy)⟩
    left_inv := by
      intro i s hs
      filter_upwards [(c i).c.open_source.eventually_mem hs] with x hx
      exact (c i).decode hx
    adapted := fun i _ hs => (c i).adapted hs
    canonical := fun i _ hs => C.canonical hC i ((c i).in_target hs)
    baseFrame := fun i _ hs => (c i).baseFrame ((c i).in_base hs)
    baseFrame_eq := fun i _ hs => (c i).base_left ((c i).in_base hs)
    frame := fun i _ hs => (c i).frame hs
    frame_eq := fun i _ hs => (c i).frame_read hs
    field := fun i => C.higgsCoeff hC i θ
    expression := by
      intro i s hs
      filter_upwards [(c i).c.open_target.eventually_mem ((c i).in_target hs)] with y hy
      exact C.expression hC i hy
    hol := fun i _ hs => C.holomorphic hC i hθ ((c i).in_target hs)
    integrable := by
      intro i s hs b d
      have hi : ContinuousAt (fun z : V => ((c i).d s,z)) ((c i).localGraph u ((c i).d s)) :=
        continuousAt_const.prodMk_nhds continuousAt_id
      filter_upwards [hi.eventually ((c i).c.open_target.eventually_mem ((c i).in_target hs))]
        with z hz
      exact C.commute hC i hθ hz b d
    overlap := fun i j _ hs hs' => (c i).higgs_overlap (c j) u hs hs' }


/-- The global endomorphism-valued field on the actual vertical spaces
along the section. Only the ambient complex atlas and the original Higgs
identities are required. -/
theorem linearized_higgs {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    (T : Cover (dolbeaultJ P D).endomorphism G) (hT : T.Smooth)
    (hη : (realHiggs P θ).Integrable T) {u : SmoothSection B V P.f}
    (hu : IsHiggsSection P u D θ) :
    ∃ A : HiggsCharts P u D θ X V,
      ∃! L : ∀ s : S, B →ₗ[ℂ] Module.End ℂ (P.T10 (u.map s)),
        A.Represents L ∧
        (∀ i s (_hs : s ∈ A.dom i) b, DifferentiableAt ℂ (A.matrix i b) (A.coord i s)) ∧
        (∀ s b d, (L s b).comp (L s d) = (L s d).comp (L s b)) := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨A,hA⟩ := baseCover_exists T
  let M := A.higgsCharts (hA hT) u (hη.changeCover A.toCover)
  exact ⟨M,M.linearized_higgs_bundle hu⟩

end NonlinearBKNMorphism.Graphs.BaseCover
