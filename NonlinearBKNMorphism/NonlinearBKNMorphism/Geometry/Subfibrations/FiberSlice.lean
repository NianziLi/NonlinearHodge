import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle

/-!
# The actual complex manifolds of the fibers

Restrict a relative holomorphic chart to one fixed fiber. The resulting
atlas on the subtype has holomorphic transitions, and the differential
of the inclusion is a complex-linear identification onto the vertical
tangent space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


open RelativeAtlas
open private product from NonlinearBKNMorphism.Geometry.Correspondence.RelativeAtlasCoordinates


namespace FiberSlice

open Linearization.Curved
open private complexC1 from NonlinearBKNMorphism.Geometry.Graphs.InducedTransition

variable (s : S)

local notation "F" => {x : X // P.f x = s}
local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => 𝓘(ℂ,V)

def adapted (x : F) : ProductChart P V :=
  product (P := P) (adapted_at P x.val).choose

theorem mem (x : F) : x.val ∈ (adapted P s x).c.source :=
  (adapted_at P x.val).choose_spec

variable (x : {x : X // P.f x = s})

local notation "q" => adapted P s x

private theorem base_mem : s ∈ (q).d.source := by
  have h := ((q).over _ (mem P s x)).1
  rwa [x.property] at h

def target : Set V := {v | ((q).d s,v) ∈ (q).c.target}

private theorem target_open : IsOpen (target P s x) :=
  (q).c.open_target.preimage (continuous_const.prodMk continuous_id)

private theorem maps {y : F} (hy : y.val ∈ (q).c.source) : (q).g y.val ∈ target P s x := by
  have h := ((q).over y.val hy).2
  rw [y.property] at h
  change ((q).d s,((q).c y.val).2) ∈ (q).c.target
  rw [← h]
  exact (q).c.map_source hy

def write (v : V) : F := by
  classical
  exact if h : v ∈ target P s x then
    ⟨(q).c.symm ((q).d s,v),((q).projection h).trans ((q).d.left_inv (base_mem P s x))⟩ else x

theorem write_val {v : V} (hv : v ∈ target P s x) :
    (write P s x v).val = (q).c.symm ((q).d s,v) := by
  simp [write,hv]

theorem write_smooth {v : V} (hv : v ∈ target P s x) :
    ContMDiffAt IV IX ∞ (Subtype.val ∘ write P s x) v := by
  have h : ContMDiffAt IV IX ∞ (fun w => ((q).d s,w)) v :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  apply (((q).invAt hv).comp v h).congr_of_eventuallyEq
  filter_upwards [(target_open P s x).eventually_mem hv] with w hw
  exact write_val P s x hw

def chart : OpenPartialHomeomorph F V where
  toFun := (q).g ∘ Subtype.val
  invFun := write P s x
  source := Subtype.val ⁻¹' (q).c.source
  target := target P s x
  map_source' _ h := maps P s x h
  map_target' v h := by
    change (write P s x v).val ∈ (q).c.source
    rw [write_val P s x h]
    exact (q).c.map_target h
  left_inv' y hy := by
    apply Subtype.ext
    rw [Function.comp_apply,write_val P s x (maps P s x hy)]
    have d := (q).decode (show y.val ∈ (q).c.source from hy)
    rw [y.property] at d
    exact d
  right_inv' v hv := by
    change (q).g (write P s x v).val = v
    rw [write_val P s x hv]
    exact congrArg Prod.snd ((q).c.right_inv hv)
  open_source := (q).c.open_source.preimage continuous_subtype_val
  open_target := target_open P s x
  continuousOn_toFun y hy :=
    (((q).fiberAt hy).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    exact continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (Subtype.val ∘ write P s x) (target P s x) from
        fun _ h => (write_smooth P s x h).continuousAt.continuousWithinAt)

@[instance_reducible]
def atlas : ChartedSpace V F where
  chartAt := chart P s
  atlas := Set.range (chart P s)
  mem_chart_source y := mem P s y
  chart_mem_atlas y := ⟨y,rfl⟩

private theorem transition (y : F) {v : V}
    (h : v ∈ ((chart P s x).symm.trans (chart P s y)).source) :
    ContDiffAt ℝ ∞ (chart P s y ∘ (chart P s x).symm) v ∧
    DifferentiableAt ℂ (chart P s y ∘ (chart P s x).symm) v := by
  let a := adapted P s y
  have hv : v ∈ target P s x := h.1
  have hy : (write P s x v).val ∈ a.c.source := h.2
  refine ⟨((a.fiberAt hy).comp v (write_smooth P s x hv)).contDiffAt,?_⟩
  rw [write_val P s x hv] at hy
  have hd : DifferentiableAt ℂ (fun t => a.g ((q).c.symm ((q).d s,t))) v :=
    ((q).rel_transition a hv hy).2
  apply hd.congr_of_eventuallyEq
  filter_upwards [(target_open P s x).eventually_mem hv] with w hw
  exact congrArg a.g (write_val P s x hw)

theorem complex :
    letI := atlas P s
    IsManifold IC 1 F := by
  let _ := atlas P s
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact (complexC1 ((chart P s x).symm.trans (chart P s y)).open_source
    (fun _ h => ((transition P s x y h).1.of_le (by simp)).contDiffWithinAt)
    (fun _ h => (transition P s x y h).2)).mono fun _ h => h.1

theorem real :
    letI := atlas P s
    IsManifold IV ∞ F := by
  let _ := atlas P s
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ _ h
  exact (transition P s x y h.1).1.contDiffWithinAt

theorem inclusion :
    letI := atlas P s
    ContMDiff IV IX ∞ (Subtype.val : F → X) := by
  let _ := atlas P s
  intro y
  rw [contMDiffAt_iff_source]
  exact (write_smooth P s y (maps P s y (mem P s y))).contMDiffWithinAt

private theorem derivative (v : V) :
    letI := atlas P s
    realD V E (Subtype.val : F → X) x v = (q).back ((q).c x.val) v := by
  let _ := atlas P s
  let _ := real P s
  let c := chart P s x
  let k (t : V) := ((q).d s,t)
  have hk : HasFDerivAt k (ContinuousLinearMap.inr ℝ B V) (c x) :=
    (hasFDerivAt_const ((q).d s) _).prodMk (hasFDerivAt_id _)
  have he : k (c x) = (q).c x.val := by
    have h := ((q).over _ (mem P s x)).2
    rw [x.property] at h
    exact Prod.ext h.symm rfl
  have hc : realD V V c x = ContinuousLinearMap.id ℝ V := mfderiv_extChartAt_self (I := IV)
  have dc : MDifferentiableAt IV IV c x :=
    (mdifferentiable_chart (I := IV) x).mdifferentiableAt (mem_chart_source V x)
  have di := (((q).invAt (y := k (c x)) (by rw [he]; exact (q).c.map_source (mem P s x))).mdifferentiableAt
    (by simp))
  have dk := hk.differentiableAt.mdifferentiableAt
  have eq : (Subtype.val : F → X) =ᶠ[𝓝 x] ((q).c.symm ∘ k) ∘ c := by
    filter_upwards [c.open_source.eventually_mem (mem P s x)] with y hy
    have d := (q).decode (show y.val ∈ (q).c.source from hy)
    rw [y.property] at d
    exact d.symm
  rw [realD_congr eq,realD_comp x (di.comp _ dk) dc,realD_comp (c x) di dk,
    realD_model,hk.fderiv,hc,he]
  rfl

/-- The inclusion of a fiber is complex-linear on tangent spaces. -/
theorem vertical (v : V) :
    letI := atlas P s
    ∃ a : verticalSpace B V P.f x.val,
      realD V E (Subtype.val : F → X) x v = a.val ∧
      realD V E (Subtype.val : F → X) x (Complex.I • v) = (P.J x.val a).val := by
  let _ := atlas P s
  rw [derivative,derivative]
  have aux (t : E) (ht : t ∈ (q).c.target) (y : X) (e : (q).c.symm t = y) :
      ∃ a : verticalSpace B V P.f y,
        (show E from (q).back t v) = a.val ∧
        (show E from (q).back t (Complex.I • v)) = (P.J y a).val := by
    subst y
    exact ⟨⟨_,(q).back_vertical ht v⟩,rfl,(q).back_complex ht v⟩
  exact aux _ ((q).c.map_source (mem P s x)) _ ((q).c.left_inv (mem P s x))

private theorem coord_deriv (v : V) :
    letI := atlas P s
    fiberComponentD B V (q).g x.val (realD V E (Subtype.val : F → X) x v) = v := by
  let _ := atlas P s
  rw [derivative]
  have he := (q).back_fiber ((q).c.map_source (mem P s x)) v
  have aux (y : X) (hy : (q).c.symm ((q).c x.val) = y) :
      fiberComponentD B V (q).g y
        (show E from (q).back ((q).c x.val) v) = v := by
    subst y
    exact he
  exact aux _ ((q).c.left_inv (mem P s x))

/-- The tangent space of the fiber is identified with the vertical kernel by
the differential of the inclusion. -/
def tangentEquiv : V ≃ₗ[ℝ] verticalSpace B V P.f x.val := by
  let _ := atlas P s
  let L := (realD V E (Subtype.val : F → X) x).toLinearMap
  have hL (v : V) : L v ∈ verticalSpace B V P.f x.val := by
    obtain ⟨a,ha,_⟩ := vertical P s x v
    exact (show L v = a.val from ha).symm ▸ a.property
  exact
    { toFun := fun v => ⟨L v,hL v⟩
      invFun := fun a => fiberComponentD B V (q).g x.val a.val
      left_inv := fun v => coord_deriv P s x v
      right_inv := fun a => (q).fiber_injective (mem P s x)
        (coord_deriv P s x (fiberComponentD B V (q).g x.val a.val))
      map_add' := fun v w => Subtype.ext (map_add L v w)
      map_smul' := fun c v => Subtype.ext (map_smul L c v) }

theorem tangentEquiv_val (v : V) :
    letI := atlas P s
    (tangentEquiv P s x v).val = realD V E (Subtype.val : F → X) x v := rfl

theorem tangentEquiv_complex (v : V) :
    tangentEquiv P s x (Complex.I • v) = P.J x.val (tangentEquiv P s x v) := by
  let _ := atlas P s
  obtain ⟨a,hv,hj⟩ := vertical P s x v
  have h : tangentEquiv P s x v = a := Subtype.ext hv
  rw [h]
  exact Subtype.ext hj

theorem map_holomorphic {A M : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace M] [ChartedSpace A M] {g : M → F}
    (hg : ContMDiff 𝓘(ℝ,A) IX ∞ (Subtype.val ∘ g))
    (h : ∀ (y : M) (v : A), ∃ a : verticalSpace B V P.f (g y).val,
      realD A E (Subtype.val ∘ g) y v = a.val ∧
      realD A E (Subtype.val ∘ g) y (Complex.I • v) = (P.J (g y).val a).val) :
    letI := atlas P s
    MDifferentiable 𝓘(ℂ,A) IC g := by
  let _ := atlas P s
  intro y
  rw [mdifferentiableAt_iff_target]
  refine ⟨(continuous_induced_rng.mpr hg.continuous).continuousAt,?_⟩
  let a := adapted P s (g y)
  have hx : (g y).val ∈ a.c.source := mem P s _
  have da := (a.fiberAt hx).mdifferentiableAt (by simp)
  have dg := (hg y).mdifferentiableAt (by simp)
  change MDifferentiableAt 𝓘(ℂ,A) IC (a.g ∘ (Subtype.val ∘ g)) y
  apply (Graphs.Suspension.complex_iff y (da.comp y dg)).mpr
  intro v
  obtain ⟨w,hv,hi⟩ := h y v
  change realD A V (a.g ∘ (Subtype.val ∘ g)) y (Complex.I • v) =
    Complex.I • realD A V (a.g ∘ (Subtype.val ∘ g)) y v
  rw [realD_comp y da dg,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hi,hv]
  exact a.cr _ hx w

end FiberSlice
end NonlinearBKNMorphism.Subfibrations
