import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveModel

/-!
# Smoothness of the projectivized bundle

We evaluate a transition in two standard charts. The vertical coordinate
is the ratio of components of the actual vector bundle transition applied
to a normalized vector. This gives smoothness of all chart changes and
of the product trivializations.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective

variable {B : Type} {S E ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {s t : S} {i j : ι} {m : ℕ} (D : ProjectiveData B S E ι m)

local notation "W₀" => Model m
local notation "X₀" => B × Model m
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E


omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem transformed (hi : s ∈ D.frames.baseSet i) (hj : s ∈ D.frames.baseSet j)
    (e : Fr) (z : W₀) :
    ∃ h : D.frames.coordChange i j s (AffineLines.realize e z) ≠ 0,
      D.unitary.lineChange i j s (point e z) =
        Projectivization.mk ℂ (D.frames.coordChange i j s (AffineLines.realize e z)) h :=
  D.unitary.lineChange_mk hi hj (AffineLines.realize e z) (frame_ne_zero e z)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem transform_ratio (hi : s ∈ D.frames.baseSet i) (hj : s ∈ D.frames.baseSet j)
    (e d : Fr) (z : W₀) :
    affineChart d (D.unitary.lineChange i j s (point e z)) =
      ratioCoord d (D.frames.coordChange i j s (AffineLines.realize e z)) := by
  obtain ⟨hn,h⟩ := D.transformed hi hj e z
  exact (congrArg (affineChart d) h).trans (chart_read d _ hn)

theorem transition (i j : ι) (s t : S) (e d : Fr) (z : X₀)
    (hz : z ∈ ((D.localChart i s e).symm.trans (D.localChart j t d)).source) :
    ContDiffAt ℝ ∞ (D.localChart j t d ∘ (D.localChart i s e).symm) z := by
  let c := chartAt B s
  let b := chartAt B t
  let g := fun w : X₀ => c.symm w.1
  let v := fun w : X₀ => D.frames.coordChange i j (g w) (AffineLines.realize e w.2)
  let q := (g z,point e z.2)
  have hc : z.1 ∈ c.target := hz.1.1.1
  have hi : g z ∈ D.frames.baseSet i := hz.1.2.1
  have hj : g z ∈ D.frames.baseSet j := hz.2.1
  have ht : g z ∈ b.source := hz.2.2.1
  have hd : (D.product j ((D.product i).symm q)).2 ∈ (affineChart d).source := hz.2.2.2
  rw [D.change (q := q) hi hj] at hd
  obtain ⟨hn,h⟩ := D.transformed hi hj e z.2
  have hv : index d (v z) ≠ 0 := (chart_source d _ hn).mp (h ▸ hd)
  have hg : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,B) ∞ g z :=
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hc)).comp z
      contDiffAt_fst.contMDiffAt
  have hb : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ b (g z) :=
    contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds ht)
  have ha := ((D.frames.change_smooth hi hj).comp z hg).contDiffAt
  have hu : ContDiffAt ℝ ∞ v z :=
    ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.contDiffAt.comp z ha).clm_apply
      (((AffineLines.realize_smooth e).restrict_scalars ℝ).contDiffAt.comp z contDiffAt_snd)
  have hr := ((ratio_smooth d _ hv).restrict_scalars ℝ).comp z hu
  apply ((hb.comp z hg).contDiffAt.prodMk hr).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually
    (((D.frames.isOpen_baseSet i).inter (D.frames.isOpen_baseSet j)).eventually_mem
      (show g z ∈ D.frames.baseSet i ∩ D.frames.baseSet j from ⟨hi,hj⟩))] with w hw
  let a := (g w,point e w.2)
  change (b ((D.product j ((D.product i).symm a)).1),
      affineChart d (D.product j ((D.product i).symm a)).2) =
    (b (g w),ratioCoord d (v w))
  rw [D.change (q := a) hw.1 hw.2]
  exact Prod.ext rfl (D.transform_ratio hw.1 hw.2 e d w.2)

instance manifold : IsManifold 𝓘(ℝ,X₀) ∞ D.Space := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,s,e,rfl⟩ ⟨j,t,d,rfl⟩ z hz
  exact (D.transition i j s t e d z hz.1).contDiffWithinAt

theorem smooth_local (i : ι) (s : S) (e : Fr) {x : D.Space}
    (hx : x ∈ (D.localChart i s e).source) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ (D.localChart i s e) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (D.chart_mem i s e)) hx

theorem smooth_inverse (i : ι) (s : S) (e : Fr) {z : X₀}
    (hz : z ∈ (D.localChart i s e).target) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ (D.localChart i s e).symm z :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (D.chart_mem i s e)) hz


theorem smooth_proj : ContMDiff 𝓘(ℝ,X₀) 𝓘(ℝ,B) ∞ D.proj := by
  intro x
  let s := D.proj x
  let c := chartAt B s
  let a := chartAt X₀ x
  have h : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ a x :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds (mem_chart_source _ _))
  have hs : s ∈ c.source := mem_chart_source _ _
  have hh : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm ((a x).1) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))
  apply (hh.comp x (contDiffAt_fst.contMDiffAt.comp x h)).congr_of_eventuallyEq
  filter_upwards [a.open_source.eventually_mem (mem_chart_source X₀ x)] with y hy
  exact (c.left_inv (show D.proj y ∈ c.source from hy.2.1)).symm

def coordinate (i : ι) (e : Fr) (x : D.Space) : W₀ := affineChart e (D.product i x).2

theorem smooth_coord (i : ι) (e : Fr) {x : D.Space}
    (hi : D.proj x ∈ D.frames.baseSet i)
    (he : (D.product i x).2 ∈ (affineChart e).source) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,W₀) ∞ (D.coordinate i e) x :=
  contDiffAt_snd.contMDiffAt.comp x (D.smooth_local i (D.proj x) e (x := x)
    ⟨hi,mem_chart_source _ _,he⟩)

theorem smooth_const (i : ι) (s : S) (hs : s ∈ D.frames.baseSet i) (p : ℙ ℂ E) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,X₀) ∞ (fun y => (D.product i).symm (y,p)) s := by
  obtain ⟨e,he⟩ := chart_cover D.rank p
  let c := chartAt B s
  let a := affineChart e
  let g := fun y => (c y,a p)
  have h : s ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c s :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds h)
  have hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,X₀) ∞ g s := hc.prodMk_space contMDiffAt_const
  have ht : g s ∈ (D.localChart i s e).target := by
    refine ⟨⟨c.map_source h,a.map_source he⟩,?_⟩
    change (c.symm (c s),a.symm (a p)) ∈ (D.product i).target
    rw [c.left_inv h,a.left_inv he]
    exact ⟨hs,mem_univ _⟩
  apply ((D.smooth_inverse i s e ht).comp s hg).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem h] with y hy
  exact congrArg (D.product i).symm (Prod.ext (c.left_inv hy).symm (a.left_inv he).symm)

open NzLean.DifferentialGeometry.Bundle214

theorem trivialization (i : ι) :
    letI := ProjectiveModel.charts D.rank
    SmoothTrivialization (B := B) (V := Model m) D.proj (D.frames.baseSet i) (D.product i) := by
  let := ProjectiveModel.charts D.rank
  refine ⟨D.frames.isOpen_baseSet i,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · intro s p x hx
    exact (D.smooth_local i s (chart_cover D.rank p).choose hx).contMDiffWithinAt
  · intro s p z hz
    exact (D.smooth_inverse i s (chart_cover D.rank p).choose
      (z := z) ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩).contMDiffWithinAt

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
