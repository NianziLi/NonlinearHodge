import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.AmbientParameterGerms

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

variable {G Z η X : Type*} [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Pointwise complex differentiability of a map into the structure
group, tested in each holomorphic coordinate chart at its value. -/
def GroupHolAt (H : Charts G Z η) (f : X → G) (x : X) : Prop :=
  ContinuousAt f x ∧ ∀ j, f x ∈ (H.c j).source → DifferentiableAt ℂ ((H.c j) ∘ f) x

variable {H : Charts G Z η} {f g : X → G} {x : X}

theorem GroupHolAt.congr (hf : GroupHolAt H f x) (he : g =ᶠ[𝓝 x] f) :
    GroupHolAt H g x := by
  refine ⟨hf.1.congr he.symm,?_⟩
  intro j hj
  rw [he.self_of_nhds] at hj
  apply (hf.2 j hj).congr_of_eventuallyEq
  exact he.mono fun _ hy => congrArg (H.c j) hy

theorem GroupHolAt.precomp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {u : Y → X} {y : Y} (hf : GroupHolAt H f (u y)) (hu : DifferentiableAt ℂ u y) :
    GroupHolAt H (f ∘ u) y :=
  ⟨hf.1.comp hu.continuousAt,fun j hj => (hf.2 j hj).comp y hu⟩

variable [Group G] {e : η}

theorem groupHol_chart {j : η} {z : X → Z} (hg : ComplexSemisimple H e)
    (hz : DifferentiableAt ℂ z x) (hj : z x ∈ (H.c j).target) :
    GroupHolAt H (fun q => (H.c j).symm (z q)) x :=
  ⟨((H.c j).symm.continuousAt hj).comp hz.continuousAt,
    fun k hk => (hg.complexAtlas j k _ hj hk).comp x hz⟩

variable [IsTopologicalGroup G]

theorem GroupHolAt.mul (hg : ComplexSemisimple H e) (hf : GroupHolAt H f x)
    (hg' : GroupHolAt H g x) : GroupHolAt H (fun y => f y * g y) x := by
  refine ⟨hf.1.mul hg'.1,?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := H.cover (f x)
  obtain ⟨j,hj⟩ := H.cover (g x)
  have hm := hg.mult i j k (H.c i (f x)) (H.c j (g x))
    ((H.c i).map_source hi) ((H.c j).map_source hj)
    (by rwa [(H.c i).left_inv hi,(H.c j).left_inv hj])
  apply (hm.comp (f := fun y => (H.c i (f y),H.c j (g y))) x
    ((hf.2 i hi).prodMk (hg'.2 j hj))).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c i).open_source.eventually_mem hi),
    hg'.1.eventually ((H.c j).open_source.eventually_mem hj)] with y h₁ h₂
  simp only [Function.comp_apply,(H.c i).left_inv h₁,(H.c j).left_inv h₂]

theorem GroupHolAt.inv (hg : ComplexSemisimple H e) (hf : GroupHolAt H f x) :
    GroupHolAt H (fun y => (f y)⁻¹) x := by
  refine ⟨hf.1.inv,?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := H.cover (f x)
  have hm := hg.inv i k (H.c i (f x)) ((H.c i).map_source hi)
    (by rwa [(H.c i).left_inv hi])
  apply (hm.comp (f := (H.c i) ∘ f) x (hf.2 i hi)).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c i).open_source.eventually_mem hi)] with y hy
  simp only [Function.comp_apply,(H.c i).left_inv hy]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

/-- Convert ambient parameter and curve coordinates to relative coordinates
on a neighborhood of an interior parameter point. -/
theorem ambient_frame (T : Parameter) (t₀ : T.Pts) (hT : IsOpen T.region)
    {p : Coord T.dim × ℂ} (hp : p.1 ∈ T.region) :
    ContinuousAt (fun q : Coord T.dim × ℂ => (q.2,ret t₀ q.1)) p :=
  continuousAt_snd.prodMk ((ret_cont hT t₀ hp).comp continuousAt_fst)

variable {G η Z : Type*} [TopologicalSpace G] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {H : Charts G Z η}

/-- In an open parameter domain the joint holomorphic extension of a
change of frame represents its actual ambient germ after swapping the
order of the two coordinates. -/
theorem ambient_group_hol (T : Parameter) (t₀ : T.Pts) (hT : IsOpen T.region)
    {p : Coord T.dim × ℂ} (hp : p.1 ∈ T.region) {g : Marked.Loc T → G}
    (hg : Marked.jointGroupAt (D := T) H g (p.2,ret t₀ p.1)) :
    GroupHolAt H (fun q : Coord T.dim × ℂ => g (q.2,ret t₀ q.1)) p := by
  have hc := ambient_frame T t₀ hT hp
  refine ⟨hg.1.comp (f := fun q : Coord T.dim × ℂ => (q.2,ret t₀ q.1)) hc,?_⟩
  intro j hj
  obtain ⟨f,hf,he⟩ := hg.2 j hj
  have hd := hf.self_of_nhds
  change DifferentiableAt ℂ f (p.2,(ret t₀ p.1).val) at hd
  rw [val_ret t₀ hp] at hd
  have hs : DifferentiableAt ℂ (fun q : Coord T.dim × ℂ => (q.2,q.1)) p :=
    differentiableAt_snd.prodMk differentiableAt_fst
  apply (hd.comp (f := fun q : Coord T.dim × ℂ => (q.2,q.1)) p hs).congr_of_eventuallyEq
  filter_upwards [hc.eventually he,
    (continuousAt_fst (p := p)).eventually (hT.eventually_mem hp)] with q hq ht
  change H.c j (g (q.2,ret t₀ q.1)) = f (q.2,(ret t₀ q.1).val) at hq
  rw [val_ret t₀ ht] at hq
  exact hq

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
