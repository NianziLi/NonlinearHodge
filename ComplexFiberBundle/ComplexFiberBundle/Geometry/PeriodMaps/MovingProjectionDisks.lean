import ComplexFiberBundle.Geometry.PeriodMaps.CurveCohomologyRank
import ComplexFiberBundle.Geometry.PeriodMaps.MovingCechOperator

noncomputable section
open Filter Topology Set
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open RelativeCurve

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    {f : X → S} {s : S}

local instance productModel : ChartedSpace (E × ℂ) (E × ℂ) := chartedSpaceSelf _

/-- A relative disk, including a neighborhood of the closed central disk
in a single projection chart. The inclusion of each nearby disk needs no
choice of a holomorphic product chart for the entire curve. -/
structure MovingDisk (D E : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    (f : X → S) (s : S) where
  center : CurveFiber f s
  param : E → ℂ → X
  read : X → ℂ
  source : Set X
  open_source : IsOpen source
  mem : center.val ∈ source
  zero : read center.val = 0
  read_hol : ∀ x ∈ source, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ read x
  base : ∀ x ∈ source, f x ∈ (chartAt E s).source
  param_read : ∀ x ∈ source, param (chartAt E s (f x)) (read x) = x
  regular : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ᶠ p in 𝓝 (chartAt E s s,z),
    ContMDiffAt 𝓘(ℂ,E × ℂ) 𝓘(ℂ,D) ⊤ (Function.uncurry param) p ∧
    param p.1 p.2 ∈ source ∧ f (param p.1 p.2) = (chartAt E s).symm p.1 ∧
      read (param p.1 p.2) = p.2

namespace MovingDisk

variable (d : MovingDisk D E f s)

def inner : Set X := {x | x ∈ d.source ∧ ‖d.read x‖ < 1/2}

def mid : Set X := {x | x ∈ d.source ∧ ‖d.read x‖ < 1}

theorem inner_open : IsOpen d.inner := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hr⟩
  exact inter_mem (d.open_source.mem_nhds hx)
    ((d.read_hol x hx).continuousAt.norm.eventually (gt_mem_nhds hr))

theorem mid_open : IsOpen d.mid := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hr⟩
  exact inter_mem (d.open_source.mem_nhds hx)
    ((d.read_hol x hx).continuousAt.norm.eventually (gt_mem_nhds hr))

theorem center_inner : d.center.val ∈ d.inner := ⟨d.mem, by simp [d.zero]⟩

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]

private theorem parameter_hol {g : E × ℂ → X} {p : E × ℂ}
    (hg : ∀ᶠ q in 𝓝 p, MDifferentiableAt 𝓘(ℂ,E × ℂ) 𝓘(ℂ,D) g q) :
    ContMDiffAt 𝓘(ℂ,E × ℂ) 𝓘(ℂ,D) ⊤ g p := by
  let c := chartAt D (g p)
  have hc := hg.self_of_nhds.continuousAt
  have hv : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ (c ∘ g) q := by
    filter_upwards [hg, hc.eventually (c.open_source.eventually_mem (mem_chart_source D (g p)))]
      with q hq hq'
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,D)) (g p)).mdifferentiableAt hq').comp q hq)
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hv
  have ha : AnalyticAt ℂ (c ∘ g) p :=
    differentiableOn_analyticOnNhd ho
      (fun z hz => (show DifferentiableAt ℂ (c ∘ g) z from hU hz).differentiableWithinAt) p hp
  refine contMDiffAt_iff.mpr ⟨hc,?_⟩
  exact (show ContDiffAt ℂ ⊤ (c ∘ g) p from ha.contDiffAt).contDiffWithinAt

theorem exists_at (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (x : CurveFiber f s) {W : Set X} (hW : W ∈ 𝓝 x.val) :
    ∃ d : MovingDisk D E f s, d.center = x ∧ d.source ⊆ W := by
  obtain ⟨a⟩ := Projection.exists_chart hf (surj x.val) dim
  let U := a.c.source ∩ interior W
  have hU : IsOpen U := a.c.open_source.inter isOpen_interior
  have hx : x.val ∈ U := ⟨a.mem,mem_interior_iff_mem_nhds.mpr hW⟩
  have hn : a.c.target ∩ a.c.symm ⁻¹' U ∈ 𝓝 (a.c x.val) :=
    inter_mem (a.c.open_target.mem_nhds (a.c.map_source a.mem))
      (a.tendsto_inv (hU.mem_nhds hx))
  obtain ⟨t,ht,h⟩ := Metric.mem_nhds_iff.mp hn
  let r : ℂ := (↑(t / 2) : ℂ)
  have hr : ‖r‖ = t/2 := by
    rw [show r = (↑(t / 2) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have nr : r ≠ 0 := norm_pos_iff.mp (hr.symm ▸ (show 0 < t / 2 by positivity))
  let v := (a.c x.val).2
  let l := fun p : E × ℂ => (p.1,v + r*p.2)
  let param := fun (u : E) (z : ℂ) => a.c.symm (l (u,z))
  let read := fun y : X => ((a.c y).2 - v) / r
  have hb (y : X) (hy : y ∈ U) :
      f y ∈ (chartAt E s).source ∧ (a.c y).1 = chartAt E s (f y) := by
    simpa only [x.property] using a.base y hy.1
  refine ⟨⟨x,param,read,U,hU,hx,?_,?_,fun y hy => (hb y hy).1,?_,?_⟩,rfl,
    fun _ hy => interior_subset hy.2⟩
  · simp [read,v]
  · intro y hy
    apply ((analyticGerms_iff D y read).mp _).self_of_nhds
    apply germ_of_mdiff D
    filter_upwards [hU.eventually_mem hy] with z hz
    have hd : DifferentiableAt ℂ (fun p : E × ℂ => (p.2 - v) / r) (a.c z) := by fun_prop
    exact (mdifferentiableAt_iff_differentiableAt.mpr hd).comp z
      (a.diff.mdifferentiableAt hz.1)
  · intro y hy
    have hl : l (chartAt E s (f y),read y) = a.c y := by
      apply Prod.ext (hb y hy).2.symm
      change v + r * read y = (a.c y).2
      rw [show read y = ((a.c y).2 - v) / r from rfl,mul_div_cancel₀ _ nr,add_sub_cancel]
    change a.c.symm (l (chartAt E s (f y),read y)) = y
    rw [hl,a.c.left_inv hy.1]
  · intro z hz
    have hl : l (chartAt E s s,z) ∈ Metric.ball (a.c x.val) t := by
      have he := (hb x.val hx).2
      rw [x.property] at he
      rw [Metric.mem_ball,Prod.dist_eq]
      change max (dist (chartAt E s s) (a.c x.val).1) (dist (v + r*z) v) < t
      rw [he,dist_self,dist_eq_norm,add_sub_cancel_left,norm_mul,hr]
      exact max_lt ht (by nlinarith)
    have hcont : Continuous l := by unfold l; fun_prop
    have hp := hcont.continuousAt.eventually (Metric.isOpen_ball.eventually_mem hl)
    filter_upwards [hp,hp.eventually_nhds] with p hp' hp''
    have htgt := (h hp').1
    refine ⟨parameter_hol ?_,(h hp').2,?_,?_⟩
    · filter_upwards [hp''] with q hq
      have hd : DifferentiableAt ℂ l q := by unfold l; fun_prop
      exact (a.diff.mdifferentiableAt_symm (h hq).1).comp q
        (mdifferentiableAt_iff_differentiableAt.mpr hd)
    · simpa only [x.property] using a.base_inv (l p) htgt
    · change ((a.c (a.c.symm (l p))).2 - v) / r = p.2
      rw [a.c.right_inv htgt]
      change (v + r*p.2 - v) / r = p.2
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ nr]

/-- Finite moving projection disks with prescribed local containment.
Only the central fiber has to be covered by the half-radius interiors. -/
theorem cover (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (family : SmoothProjectiveCurves f) (s : S) (W : CurveFiber f s → Set X)
    (hW : ∀ x, W x ∈ 𝓝 x.val) :
    ∃ A : Finset (MovingDisk D E f s), (∀ d : A, d.val.source ⊆ W d.val.center) ∧
      ∀ x : CurveFiber f s, ∃ d : A, x.val ∈ d.val.inner := by
  classical
  let _ : CompactSpace (CurveFiber f s) := (CompactFamilyCharts.compact_regular family s).1
  choose a ha hw using fun x : CurveFiber f s => exists_at hf surj dim x (hW x)
  obtain ⟨B,hB⟩ := isCompact_univ.elim_finite_subcover
    (fun x : CurveFiber f s => Subtype.val ⁻¹' (a x).inner : CurveFiber f s → Set (CurveFiber f s))
    (fun x => (a x).inner_open.preimage continuous_subtype_val) (by
      intro x _
      have hh := (a x).center_inner
      rw [ha x] at hh
      exact mem_iUnion.mpr ⟨x,hh⟩)
  refine ⟨B.image a,?_,?_⟩
  · rintro ⟨b,hb⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    change (a x).source ⊆ W (a x).center
    rw [ha x]
    exact hw x
  · intro x
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hB (mem_univ x))
    obtain ⟨h,hm⟩ := mem_iUnion.mp hy
    exact ⟨⟨a y,Finset.mem_image.mpr ⟨y,h,rfl⟩⟩,hm⟩

end MovingDisk
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
