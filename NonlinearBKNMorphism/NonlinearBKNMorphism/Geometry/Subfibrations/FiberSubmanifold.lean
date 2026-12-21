import NonlinearBKNMorphism.Geometry.Subfibrations.SliceChart
import NonlinearBKNMorphism.Geometry.Graphs.InducedTransition
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothChartJ

/-!
# Complex submanifold structure of a level set

Restrict the submersion charts to the whole intersection with a level set.
The complex transition maps are restrictions of the ambient transitions.
The inclusion of this very subtype is a smooth immersion with complex-linear
derivative.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Filter Set
open scoped Topology ContDiff Manifold

variable {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]

/-- Smooth submersion coordinates along a specified fiber. -/
structure FiberCoordinates (B W : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    [ChartedSpace (B × W) T] [ChartedSpace B S] (f : T → S) (s : S) where
  c : {x // f x = s} → OpenPartialHomeomorph T (B × W)
  mem : ∀ x, x.val ∈ (c x).source
  forward : ∀ x, ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ (c x) (c x).source
  inverse : ∀ x, ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ (c x).symm (c x).target
  maps : ∀ x t, t ∈ (c x).source → f t ∈ (chartAt B s).source
  projects : ∀ x t, t ∈ (c x).source → (c x t).1 = chartAt B s (f t)
  linear : ∀ x t, t ∈ (c x).source → ∀ v, D (B × W) (B × W) (c x) t (Complex.I • v) =
    Complex.I • D (B × W) (B × W) (c x) t v

namespace FiberCoordinates

variable {B W : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    [ChartedSpace (B × W) T] [ChartedSpace B S]
    {f : T → S} {s : S} (C : FiberCoordinates B W f s)

local notation "Y₀" => {x : T // f x = s}
local notation "a₀" => chartAt B s s
local notation "E" => B × W

/-- The restricted coordinate system records both directions of the
identification with a slice of the ambient target. -/
structure Restriction (C : FiberCoordinates B W f s) (x : Y₀) where
  r : OpenPartialHomeomorph Y₀ W
  source : r.source = Subtype.val ⁻¹' (C.c x).source
  target : r.target = {z : W | (a₀,z) ∈ (C.c x).target}
  snd : ∀ y, r y = (C.c x y.val).2
  reads : ∀ y, y ∈ r.source → C.c x y.val = (a₀,r y)
  inv : ∀ z, z ∈ r.target → (r.symm z).val = (C.c x).symm (a₀,z)

def restrict (x : Y₀) : C.Restriction x := by
  classical
  let c := C.c x
  let q := chartAt B s
  let R : Set Y₀ := Subtype.val ⁻¹' c.source
  let Z := {z : W | (q s,z) ∈ c.target}
  let a (z : W) := (q s,z)
  have ha : Continuous a := continuous_const.prodMk continuous_id
  have fiber_eq (z : W) (hz : z ∈ Z) : f (c.symm (a z)) = s := by
    apply q.injOn (C.maps x _ (c.map_target hz)) (mem_chart_source B s)
    rw [← C.projects x _ (c.map_target hz)]
    exact congrArg Prod.fst (c.right_inv hz)
  let g := fun z : W => if hz : z ∈ Z then
      (⟨c.symm (a z),fiber_eq z hz⟩ : Y₀) else x
  have on_Z (z : W) (hz : z ∈ Z) : (g z).val = c.symm (a z) := by
    simp only [g,dite_eq_left hz]
  let h (y : Y₀) := (c y.val).2
  have reads (y : Y₀) (hy : y ∈ R) : c y.val = (q s,h y) :=
    Prod.ext ((C.projects x _ hy).trans (congrArg q y.property)) rfl
  have to_Z : MapsTo h R Z := by
    intro y hy
    change (q s,h y) ∈ c.target
    rw [← reads y hy]
    exact c.map_source hy
  have to_R : MapsTo g Z R := by
    intro z hz
    change (g z).val ∈ c.source
    rw [on_Z _ hz]
    exact c.map_target hz
  have left : LeftInvOn g h R := by
    intro y hy
    apply Subtype.ext
    rw [on_Z _ (to_Z hy),show a (h y) = _ from (reads y hy).symm,c.left_inv hy]
  have right : LeftInvOn h g Z := by
    intro z hz
    unfold h
    rw [on_Z _ hz,c.right_inv hz]
  have hh : ContinuousOn h R := continuous_snd.comp_continuousOn
    (c.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy => hy))
  have hg : ContinuousOn g Z := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact (c.symm.continuousOn.comp ha.continuousOn (fun _ hz => hz)).congr on_Z
  let r : OpenPartialHomeomorph Y₀ W :=
    { toFun := h
      invFun := g
      source := R
      target := Z
      map_source' := to_Z
      map_target' := to_R
      left_inv' := left
      right_inv' := right
      continuousOn_toFun := hh
      continuousOn_invFun := hg
      open_source := c.open_source.preimage continuous_subtype_val
      open_target := c.open_target.preimage ha }
  exact ⟨r,rfl,rfl,fun _ => rfl,reads,on_Z⟩

theorem mem_source (x : Y₀) : x ∈ (C.restrict x).r.source := by
  rw [(C.restrict x).source]
  exact C.mem x

@[instance_reducible]
def charts : ChartedSpace W Y₀ where
  atlas := Set.range (fun x => (C.restrict x).r)
  chartAt x := (C.restrict x).r
  mem_chart_source := C.mem_source
  chart_mem_atlas x := ⟨x,rfl⟩

def adapted (x : Y₀) : Graphs.ComplexCoordinates.Chart
    (fun _ : T => (Complex.I • LinearMap.id : E →ₗ[ℝ] E)) E where
  e := C.c x
  forward t ht := ((C.forward x).contMDiffAt ((C.c x).open_source.mem_nhds ht)).of_le
    (by simp)
  inverse z hz := ((C.inverse x).contMDiffAt ((C.c x).open_target.mem_nhds hz)).of_le
    (by simp)
  cr t ht v := C.linear x t ht v

theorem transition (x y : Y₀) :
    ContDiffOn ℂ 1 ((C.restrict y).r ∘ (C.restrict x).r.symm)
      ((C.restrict x).r.symm.trans (C.restrict y).r).source := by
  let a (z : W) := (a₀,z)
  have ht : ContDiffOn ℂ 1 (C.c y ∘ (C.c x).symm)
      ((C.c x).symm.trans (C.c y)).source :=
    (C.adapted x).transition (C.adapted y)
  have hm : MapsTo a ((C.restrict x).r.symm.trans (C.restrict y).r).source
      ((C.c x).symm.trans (C.c y)).source := by
    intro z hz
    have hx : z ∈ (C.restrict x).r.target := hz.1
    have hy : (C.restrict x).r.symm z ∈ (C.restrict y).r.source := hz.2
    rw [(C.restrict y).source, Set.mem_preimage, (C.restrict x).inv z hx] at hy
    rw [(C.restrict x).target] at hx
    exact ⟨hx,hy⟩
  have ha : ContDiff ℂ 1 a := contDiff_const.prodMk contDiff_id
  apply (contDiff_snd.comp_contDiffOn (ht.comp ha.contDiffOn hm)).congr
  intro z hz
  simp only [Function.comp_apply, (C.restrict y).snd,(C.restrict x).inv z hz.1,a]

theorem manifold : letI := C.charts
    IsManifold 𝓘(ℂ,W) 1 Y₀ := by
  let _ := C.charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact (C.transition x y).mono fun _ h => h.1

variable [FiniteDimensional ℂ W]

theorem smooth : letI := C.charts
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (Subtype.val : Y₀ → T) := by
  let _ := C.charts
  let _ := C.manifold
  let _ := Graphs.realBaseSmooth W Y₀
  intro x
  let r := (C.restrict x).r
  let a (z : W) := (a₀,z)
  have hf : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ r r.source := contMDiffOn_chart
  have ha : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ a :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hm : MapsTo (a ∘ r) r.source (C.c x).target := by
    intro y hy
    change (a₀,r y) ∈ (C.c x).target
    rw [← (C.restrict x).reads y hy]
    rw [(C.restrict x).source] at hy
    exact (C.c x).map_source hy
  have hs : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (Subtype.val : Y₀ → T) r.source := by
    apply ((C.inverse x).comp (ha.comp_contMDiffOn hf) hm).congr
    intro y hy
    change y.val = (C.c x).symm (a₀,r y)
    rw [← (C.restrict x).reads y hy]
    rw [(C.restrict x).source] at hy
    exact ((C.c x).left_inv hy).symm
  exact hs.contMDiffAt (r.open_source.mem_nhds (C.mem_source x))

theorem velocity (x : Y₀) (v : W) : letI := C.charts
    D E E (C.c x) x.val (D W E (Subtype.val : Y₀ → T) x v) =
      (0,D W W (C.restrict x).r x v) := by
  let _ := C.charts
  let _ := C.manifold
  let _ := Graphs.realBaseSmooth W Y₀
  let r := (C.restrict x).r
  have hf : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ r r.source := contMDiffOn_chart
  have h : C.c x ∘ (Subtype.val : Y₀ → T) =ᶠ[𝓝 x] (fun t : W => (a₀,t)) ∘ r :=
    (r.open_source.eventually_mem (C.mem_source x)).mono (C.restrict x).reads
  have d := h.mfderiv_eq (I := 𝓘(ℝ,W)) (I' := 𝓘(ℝ,E))
  have hc := ((C.forward x).contMDiffAt
    ((C.c x).open_source.mem_nhds (C.mem x))).mdifferentiableAt (by simp)
  have hi := (C.smooth x).mdifferentiableAt (by simp)
  have hr := (hf.contMDiffAt (r.open_source.mem_nhds (C.mem_source x))).mdifferentiableAt
    (by simp)
  have ht : HasFDerivAt (fun t : W => (a₀,t)) (ContinuousLinearMap.inr ℝ B W) (r x) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  rw [mfderiv_comp x hc hi, mfderiv_comp x ht.differentiableAt.mdifferentiableAt hr,
    mfderiv_eq_fderiv,ht.fderiv] at d
  exact DFunLike.congr_fun d v

theorem injective (x : Y₀) : letI := C.charts
    Function.Injective (D W E (Subtype.val : Y₀ → T) x) := by
  let _ := C.charts
  let _ := C.manifold
  let _ := Graphs.realBaseSmooth W Y₀
  let r := (C.restrict x).r
  have hf : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ r r.source := contMDiffOn_chart
  have hb : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ r.symm r.target := contMDiffOn_chart_symm
  have hl : Function.LeftInverse (chartInverse r x) (D W W r x) :=
    chartInverse_forward r hf hb x (C.mem_source x)
  intro v w h
  have e := C.velocity x v
  rw [h,C.velocity] at e
  exact hl.injective (congrArg Prod.snd e.symm)

theorem hol (x : Y₀) (v : W) : letI := C.charts
    D W E (Subtype.val : Y₀ → T) x (Complex.I • v) =
      Complex.I • D W E (Subtype.val : Y₀ → T) x v := by
  let _ := C.charts
  let _ := C.manifold
  have h : Function.Injective (D E E (C.c x) x.val) :=
    ((C.adapted x).left (C.mem x)).injective
  apply h
  rw [C.velocity, C.linear x _ (C.mem x), C.velocity]
  apply Prod.ext
  · exact (show Complex.I • (0 : B) = 0 from smul_zero _).symm
  · exact FiberBlocks.chartAt_deriv_I x x (C.mem_source x) v

end FiberCoordinates
end NonlinearBKNMorphism.Coupling.Global
