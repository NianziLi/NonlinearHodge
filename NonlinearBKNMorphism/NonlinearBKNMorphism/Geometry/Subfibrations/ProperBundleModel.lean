import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleFiber
import NonlinearBKNMorphism.Geometry.Subfibrations.GeneralProjection

/-!
# Proper complex submersions with arbitrary source model

Take the full system of projection charts as a second complex atlas on
the same space. The identity maps are smooth in both directions. The
level set, its inclusion, and the resulting product maps concern the
original space and its original manifold structure.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Filter Set Topology Coupling.Global Graphs.ComplexCoordinates Bochner.FiberBlocks
open scoped Manifold ContDiff

variable {B E T S : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]
  [TopologicalSpace T] [T2Space T] [ChartedSpace E T] [IsManifold 𝓘(ℂ,E) 1 T]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : T → S}

local notation "W" => RankModel ℂ (Module.finrank ℂ E - Module.finrank ℂ B)
local notation "R" => B × W
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,R)
local notation "IB" => 𝓘(ℝ,B)
local notation "IW" => 𝓘(ℝ,W)
local notation "Y" s => {x : T // f x = s}

theorem proper_model (hf : ContMDiff IE IB ∞ f)
    (lin : ∀ x v, D E B f x (Complex.I • v) = Complex.I • D E B f x v)
    (onto : ∀ x, Function.Surjective (D E B f x))
    (hp : IsProperMap f) (s : S) (hs : ∃ x, f x = s) :
    ∃ A : ChartedSpace W (Y s), letI := A
      CompactSpace (Y s) ∧ IsManifold 𝓘(ℂ,W) 1 (Y s) ∧
      ContMDiff IW IE ∞ (Subtype.val : (Y s) → T) ∧
      MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) (Subtype.val : (Y s) → T) ∧
      (∀ x : Y s, Function.Injective (D W E (Subtype.val : (Y s) → T) x)) ∧
      ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × (Y s))),
        IsOpen U ∧ s ∈ U ∧ e.source = f ⁻¹' U ∧ e.target = U ×ˢ univ ∧
        (∀ x ∈ e.source, (e x).1 = f x) ∧ (∀ x : Y s, e x.val = (s,x)) ∧
        ContMDiffOn IE ((IB).prod IW) ∞ e e.source ∧
        ContMDiffOn ((IB).prod IW) IE ∞ e.symm e.target := by
  classical
  choose c hm hd hi hb hq hc using family_submersion_chart hf lin onto
  let J (_ : T) : E →ₗ[ℝ] E := Complex.I • LinearMap.id
  let G : Cover J R := {
    atPoint := fun x =>
      { e := c x
        forward := fun t ht => ((hd x).contMDiffAt ((c x).open_source.mem_nhds ht)).of_le
          (by simp)
        inverse := fun t ht => ((hi x).contMDiffAt ((c x).open_target.mem_nhds ht)).of_le
          (by simp)
        cr := hc x }
    mem := hm }
  let _ := G.charts
  let _ := G.manifold
  let _ := Graphs.realBaseSmooth R T
  let _ := Graphs.realBaseSmooth E T
  let _ := Graphs.realBaseSmooth B S
  have h₁ : ContMDiff IE IR ∞ (id : T → T) := by
    intro x
    rw [contMDiffAt_iff_target]
    exact ⟨continuousAt_id,(hd x).contMDiffAt ((c x).open_source.mem_nhds (hm x))⟩
  have h₂ : ContMDiff IR IE ∞ (id : T → T) := by
    intro x
    rw [contMDiffAt_iff_source]
    exact ((hi x).contMDiffAt
      ((c x).open_target.mem_nhds ((c x).map_source (hm x)))).contMDiffWithinAt
  let C : FiberCoordinates B W f s := {
    c := fun x => chartAt R x.val
    mem := fun x => mem_chart_source _ _
    forward := fun _ => contMDiffOn_chart
    inverse := fun _ => contMDiffOn_chart_symm
    maps := by
      intro x t ht
      rw [← x.property]
      exact hb x.val t ht
    projects := by
      intro x t ht
      exact (hq x.val t ht).trans (congrArg (fun u => chartAt B u (f t)) x.property)
    linear := fun x t ht => chartAt_deriv_I x.val t ht }
  let _ := C.charts
  obtain ⟨U,e,ho,hu,ha,ht,hf',he,hfwd,hinv⟩ := proper C hp hs
  have smooth : ContMDiff IW IE ∞ (Subtype.val : (Y s) → T) := h₂.comp C.smooth
  refine ⟨C.charts,isCompact_iff_compactSpace.mp
    (hp.isCompact_preimage (isCompact_singleton (x := s))),C.manifold,smooth,?_,?_,
    U,e,ho,hu,ha,ht,hf',he,?_,h₂.comp_contMDiffOn hinv⟩
  · intro x
    let d : Chart J E := {
      e := chartAt E x.val
      forward := fun t ht => (contMDiffOn_chart.contMDiffAt
        ((chartAt E x.val).open_source.mem_nhds ht)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      inverse := fun t ht => (contMDiffOn_chart_symm.contMDiffAt
        ((chartAt E x.val).open_target.mem_nhds ht)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      cr := chartAt_deriv_I x.val }
    let a (w : W) := (chartAt B s s,w)
    let r := (C.restrict x).r
    have ha' : DifferentiableAt ℂ a (r x) := (hasFDerivAt_prodMk_right (chartAt B s s) (r x)).differentiableAt
    have hx : a (r x) = c x.val x.val := ((C.restrict x).reads x (C.mem_source x)).symm
    have ht' : a (r x) ∈ (c x.val).target := hx.symm ▸ (c x.val).map_source (hm x.val)
    have hs' : id ((c x.val).symm (a (r x))) ∈ d.e.source := by
      rw [hx,(c x.val).left_inv (hm x.val)]
      exact mem_chart_source _ _
    have hd' := (G.atPoint x.val).holomorphic d (f := id) (y := a (r x)) ht' hs'
      mdifferentiableAt_id (by simp)
    rw [mdifferentiableAt_iff]
    refine ⟨(smooth x).continuousAt,DifferentiableAt.differentiableWithinAt ?_⟩
    apply (hd'.comp (r x) ha').congr_of_eventuallyEq
    filter_upwards [r.open_target.eventually_mem (r.map_source (C.mem_source x))] with w hw
    exact congrArg d.e ((C.restrict x).inv w hw)
  · intro x v w hv
    have hd' := mfderiv_comp x ((h₁ x.val).mdifferentiableAt (by simp))
      ((smooth x).mdifferentiableAt (by simp))
    exact C.injective x ((DFunLike.congr_fun hd' v).trans
      ((congrArg (D E R (id : T → T) x.val) hv).trans (DFunLike.congr_fun hd' w).symm))
  · intro x hx
    exact ((hfwd.contMDiffAt (e.open_source.mem_nhds hx)).comp x (h₁ x)).contMDiffWithinAt

end NonlinearBKNMorphism.Subfibrations.ProperBundle

