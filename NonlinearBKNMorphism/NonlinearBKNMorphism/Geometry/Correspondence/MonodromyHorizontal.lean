import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyTransport
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The horizontal differential equation on the monodromy quotient

On the quotient the intrinsic equation for horizontal lifts is equivalent
to locally constant fiber coordinates. The proof uses convex pieces in
the range of a chart with corners and applies at the ends of the closed
interval as well as at its interior points.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set Topology
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u v w

section Zero

variable {E H T V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace T] [ChartedSpace H T] [IsManifold J 1 T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local zero derivative implies local constancy even at a boundary point. -/
theorem constant_at_zero {t : T} {f : T → V}
    (h : ∀ᶠ s in 𝓝 t, HasMFDerivAt J 𝓘(ℝ,V) f s 0) :
    ∀ᶠ s in 𝓝 t, f s = f t := by
  let e := extChartAt J t
  have he : Tendsto e.symm (𝓝[range J] (e t)) (𝓝 t) := by
    have h₁ := (mdifferentiableWithinAt_extChartAt_symm (I := J)
      (x := t) (e.map_source (mem_extChartAt_source t))).continuousWithinAt.tendsto
    change Tendsto e.symm (𝓝[range J] (e t)) (𝓝 (e.symm (e t))) at h₁
    rwa [e.left_inv (mem_extChartAt_source t)] at h₁
  obtain ⟨r,hr,hsub⟩ : ∃ r > 0, Metric.ball (e t) r ∩ range J ⊆ e.target ∩
      {z | HasMFDerivAt J 𝓘(ℝ,V) f (e.symm z) 0} :=
    Metric.mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin t)
      (he.eventually h))
  let U := Metric.ball (e t) r ∩ range J
  have hd (z : E) (hz : z ∈ U) : HasFDerivWithinAt (f ∘ e.symm) (0 : E →L[ℝ] V) U z := by
    obtain ⟨ht,hf⟩ := hsub hz
    have hm := mdifferentiableWithinAt_extChartAt_symm (I := J) (x := t) ht
    have hg := hf.comp_hasMFDerivWithinAt z hm.hasMFDerivWithinAt
    rw [ContinuousLinearMap.zero_comp] at hg
    exact (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hg).mono inter_subset_right
  have hu : e ⁻¹' U ∈ 𝓝 t := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source _)
    rw [show U = range J ∩ Metric.ball (e t) r from inter_comm _ _]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hr)
  have ht : t ∈ e.source := mem_extChartAt_source t
  filter_upwards [hu,chart_source_mem_nhds H t] with s hs hs'
  have hc : Convex ℝ U := (convex_ball _ _).inter J.convex_range
  have hb : e t ∈ U := (show t ∈ e ⁻¹' U from mem_of_mem_nhds hu)
  have hn := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun _ => (0 : E →L[ℝ] V)) (C := 0) hd (fun _ _ => by simp) hb
      (show e s ∈ U from hs)
  have hsrc : s ∈ e.source := by rw [show e.source = _ from extChartAt_source _ _]; exact hs'
  simp only [Function.comp_apply,e.left_inv ht,e.left_inv hsrc,zero_mul] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

end Zero

local instance diffRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance diffRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}}

namespace CoverAtlas

variable {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]
    (D : CoverAtlas K B R S) (L : ReductiveOfKahlerType K) [D.ContinuousDeck]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]
    {E H T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace T] [ChartedSpace H T]
    {g : T → S} {x : T → D.Space L}

local notation "IX" => 𝓘(ℝ,B × L.Y.model)

/-- The vertical component in a sheet has zero derivative along solutions
of the horizontal equation. -/
theorem fiber_derivative (p : R) (r : S) (y : L.Y.carrier) {t : T}
    (ht : x t ∈ (D.localChart L p r y).source) (hx : MDifferentiableAt J IX x t)
    (hd : ∀ v : E, mfderiv J IX x t v = D.horizontal L (x t) (mfderiv J 𝓘(ℝ,B) g t v)) :
    HasMFDerivAt J 𝓘(ℝ,L.Y.model) (Prod.snd ∘ D.localChart L p r y ∘ x) t 0 := by
  let e := D.localChart L p r y
  let a := ContinuousLinearMap.snd ℝ B L.Y.model
  have he : ContMDiffAt IX IX ∞ e (x t) := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (D.localChart_mem L p r y)) ht
  have ha : HasMFDerivAt IX 𝓘(ℝ,L.Y.model) a (e (x t)) a :=
    hasMFDerivAt_iff_hasFDerivAt.mpr a.hasFDerivAt
  have hh := (he.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hx.hasMFDerivAt
  have heq : (show (B × L.Y.model) →L[ℝ] L.Y.model from a).comp
      ((ComplexCoordinates.realD (B × L.Y.model) (B × L.Y.model) e (x t)).comp
        (show E →L[ℝ] (B × L.Y.model) from mfderiv J IX x t)) = 0 := by
    ext v
    have h := D.chart_horizontal L p r y ht (mfderiv J 𝓘(ℝ,B) g t v)
    rw [← hd v] at h
    exact congrArg Prod.snd h
  have h₁ := ha.comp t hh
  exact heq ▸ h₁

variable [IsManifold J 1 T]

/-- A differentiable lift satisfying the horizontal equation is parallel
in each local product chart. -/
theorem parallel_of_horizontal (hproj : D.project L ∘ x = g) (hx : MDifferentiable J IX x)
    (hd : ∀ t, ∀ v : E, mfderiv J IX x t v = D.horizontal L (x t) (mfderiv J 𝓘(ℝ,B) g t v)) :
    D.ParallelAlong L g x := by
  refine ⟨hx.continuous,fun t => ?_⟩
  obtain ⟨p,y,hp⟩ := D.onto L (x t)
  have hbase : D.π p = g t := (congrArg (D.project L) hp).trans (congrFun hproj t)
  refine ⟨p,y,hbase,hp,?_⟩
  let e := D.localChart L p (D.π p) y
  have hy : D.coord L p (x t) = y := by
    rw [← hp]; exact (D.inverse_near L p).self_of_nhds _
  have ht : x t ∈ e.source := by
    rw [← hp]
    refine ⟨D.sheet_center _,mem_chart_source _ _,?_⟩
    change D.coord L p (D.point L p y) ∈ (chartAt L.Y.model y).source
    rw [(D.inverse_near L p).self_of_nhds]
    exact mem_chart_source _ _
  have hsrc := (hx t).continuousAt.eventually (e.open_source.eventually_mem ht)
  have hc := constant_at_zero (J := J) (t := t) (f := Prod.snd ∘ e ∘ x)
    (hsrc.mono fun s hs => D.fiber_derivative L p (D.π p) y hs (hx s) (hd s))
  filter_upwards [hc,hsrc] with s hs hse
  have hv : D.coord L p (x s) = D.coord L p (x t) :=
    (chartAt L.Y.model y).injOn hse.2.2 ht.2.2 hs
  have he : D.point L (D.branch p (D.project L (x s))) (D.coord L p (x s)) = x s :=
    (D.chart L p).left_inv hse.1
  rw [hv,hy,show D.project L (x s) = g s from congrFun hproj s] at he
  exact he.symm

theorem parallel_iff_horizontal (hg : MDifferentiable J 𝓘(ℝ,B) g) :
    D.ParallelAlong L g x ↔ D.project L ∘ x = g ∧ MDifferentiable J IX x ∧
      ∀ t, ∀ v : E, mfderiv J IX x t v = D.horizontal L (x t) (mfderiv J 𝓘(ℝ,B) g t v) :=
  ⟨fun h => ⟨h.projects,fun t => (h.horizontal (hg t)).1,fun t => (h.horizontal (hg t)).2⟩,
    fun h => D.parallel_of_horizontal L h.1 h.2.1 h.2.2⟩

end CoverAtlas

namespace PathCover

attribute [local instance] underlyingReal
open unitInterval

variable (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]

/-- Existence and uniqueness of a horizontal solution to the actual
Ehresmann equation along a differentiable closed-interval path. -/
theorem exists_unique_horizontal {s z : K.S.carrier} (γ : Path s z)
    (hg : MDifferentiable (𝓡∂ 1) 𝓘(ℝ,K.S.model) γ)
    (x₀ : (atlas K).Space L) (hx : (atlas K).project L x₀ = s) :
    ∃! x : I → (atlas K).Space L,
      ((atlas K).project L ∘ x = γ ∧
        MDifferentiable (𝓡∂ 1) 𝓘(ℝ,K.S.model × L.Y.model) x ∧
        ∀ t v, mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model × L.Y.model) x t v =
          (realConnection L).lift (x t) (mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model) γ t v)) ∧
      x 0 = x₀ := by
  obtain ⟨x,⟨hp,h₀⟩,hu⟩ := exists_unique_parallel L γ x₀ hx
  refine ⟨x,⟨((atlas K).parallel_iff_horizontal L hg).mp hp,h₀⟩,?_⟩
  rintro y ⟨hd,hy⟩
  exact hu y ⟨((atlas K).parallel_iff_horizontal L hg).mpr hd,hy⟩

/-- The endpoint map of the intrinsic horizontal differential equation on
a loop acts by the representation itself in the reference fiber. -/
theorem monodromy_of_horizontal (a : K.PiOne) (δ : Path K.s₀.as K.s₀.as)
    (hδ : Path.Homotopic.Quotient.mk δ = a.asIso.hom)
    (x : I → (atlas K).Space L) (y : L.Y.carrier)
    (h₀ : x 0 = (atlas K).point L (origin K) y)
    (hp : (atlas K).project L ∘ x = δ)
    (hx : MDifferentiable (𝓡∂ 1) 𝓘(ℝ,K.S.model × L.Y.model) x)
    (hd : ∀ t v, mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model × L.Y.model) x t v =
      (realConnection L).lift (x t) (mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model) δ t v)) :
    x 1 = (atlas K).point L (origin K) (L.act (L.ρ a) y) := by
  have h := (atlas K).parallel_of_horizontal L hp hx hd
  have he := h.unique δ.continuous (travel_parallel L (origin K) δ y) 0
    (h₀.trans (travel_source L (origin K) δ y).symm)
  exact (congrFun he 1).trans (travel_monodromy L y a δ hδ)

end PathCover

end NonlinearBKNMorphism.Graphs.Suspension
