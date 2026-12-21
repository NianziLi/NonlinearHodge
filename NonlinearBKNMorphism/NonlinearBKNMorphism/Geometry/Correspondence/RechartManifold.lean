import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler
import Mathlib.CategoryTheory.Conj

/-!
# Change of the normed model of a complex manifold

The manifold keeps its carrier, topology and chart domains. Composing
each chart with a complex linear equivalence gives a biholomorphically
equivalent atlas. The tangent map of the identity is the same linear
equivalence at every point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Rechart

open NonlinearHodge.PaperGeometry CategoryTheory
open Filter Set
open scoped Manifold ContDiff Topology
universe u
set_option maxHeartbeats 650000

variable (Y : ComplexManifold.{u}) {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃L[ℂ] Y.model)

local notation "V" => Y.model
local notation "X" => Y.carrier
local notation "J" => 𝓘(ℂ,V)
local notation "I" => 𝓘(ℂ,E)

@[instance_reducible] def charts : ChartedSpace E X where
  atlas := (fun e : OpenPartialHomeomorph X V => e.trans
    b.symm.toHomeomorph.toOpenPartialHomeomorph) '' atlas V X
  chartAt x := (chartAt V x).trans b.symm.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source V x,Set.mem_univ _⟩
  chart_mem_atlas x := ⟨chartAt V x,chart_mem_atlas V x,rfl⟩

omit [FiniteDimensional ℂ E] in
private theorem compatible :
    let _ := charts Y b
    IsManifold I ω X := by
  let _ := charts Y b
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩
  have hs := (StructureGroupoid.compatible (contDiffGroupoid ω J) he hf).1
  apply (b.symm.contDiff.comp_contDiffOn ((show ContDiffOn ℂ ω
    (f ∘ e.symm) _ from hs).comp b.contDiff.contDiffOn ?_))
  rintro x ⟨hx,_⟩
  exact ⟨⟨hx.1.2,hx.2.1⟩,mem_range_self (b x)⟩

def space : ComplexManifold.{u} where
  carrier := X
  model := E
  normModel := inferInstance
  complexModel := inferInstance
  finiteModel := inferInstance
  topology := inferInstance
  charted := charts Y b
  smoothAtlas := compatible Y b
  hausdorff := inferInstance
  countableBasis := inferInstance

def forward : Y.carrier → (space Y b).carrier := fun y => y

def back : (space Y b).carrier → Y.carrier := fun y => y

local notation "Q" => 𝓘(ℂ,ComplexManifold.model (space Y b))

theorem forward_diff : MDifferentiable J Q (forward Y b) := by
  intro y
  refine (mdifferentiableAt_iff _ _).mpr ⟨continuousAt_id,?_⟩
  rw [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ]
  have he := (chartAt V y).open_target.mem_nhds (mem_chart_target V y)
  apply b.symm.differentiableAt.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact congrArg b.symm ((chartAt V y).right_inv hz)

theorem back_diff : MDifferentiable Q J (back Y b) := by
  intro y
  refine (mdifferentiableAt_iff _ _).mpr ⟨continuousAt_id,?_⟩
  rw [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ]
  let e := chartAt V (back Y b y)
  have he : ∀ᶠ z in 𝓝 (b.symm (e (back Y b y))), b z ∈ e.target := by
    apply b.continuous.continuousAt.eventually
    rw [b.apply_symm_apply]
    exact e.open_target.eventually_mem (mem_chart_target V (back Y b y))
  apply b.differentiableAt.congr_of_eventuallyEq
  filter_upwards [he] with z hz using e.right_inv hz

theorem forward_jac (y : Y.carrier) (v : V) :
    (show E from mfderiv J Q (forward Y b) y v) = b.symm v := by
  unfold mfderiv
  rw [ite_eq_left (forward_diff Y b y),modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  let e := chartAt V y
  have he : b.symm ∘ e ∘ e.symm =ᶠ[𝓝 (e y)] b.symm := by
    filter_upwards [e.open_target.mem_nhds (mem_chart_target V y)]
      with z hz using congrArg b.symm (e.right_inv hz)
  change fderiv ℂ (b.symm ∘ e ∘ e.symm) (e y) v = _
  rw [he.fderiv_eq,b.symm.hasFDerivAt.fderiv]
  rfl

theorem back_jac (y : (space Y b).carrier) (v : E) :
    (show V from mfderiv Q J (back Y b) y v) = b v := by
  have hd := mfderiv_comp y (forward_diff Y b _) (back_diff Y b y)
  change mfderiv Q Q (id : (space Y b).carrier → _) y = _ at hd
  rw [mfderiv_id] at hd
  have he : b.symm (mfderiv Q J (back Y b) y v) = v :=
    (forward_jac Y b _ _).symm.trans (DFunLike.congr_fun hd.symm v)
  exact b.symm_apply_eq.mp he

def iso : Y ≅ space Y b where
  hom := (show ComplexManifold.HolomorphicMap Y _ from ⟨forward Y b,forward_diff Y b⟩)
  inv := (show ComplexManifold.HolomorphicMap _ Y from ⟨back Y b,back_diff Y b⟩)
  hom_inv_id := rfl
  inv_hom_id := rfl

end NonlinearBKNMorphism.Rechart
