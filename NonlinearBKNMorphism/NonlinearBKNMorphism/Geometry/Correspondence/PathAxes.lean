import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionHodge
import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates

/-!
# Adapted charts on a path suspension

Translate a base chart at the projected point and shrink the unit ball
into individual fiber charts by constant complex scalars. Every point
of the reference fiber gives a chart on a common domain. The images
cover a saturated open set and the monodromy connection has zero
vertical component in each of the new coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open Hamiltonian Coupling Sections LocalField Global TopologicalSpace Filter Set
open scoped Manifold ContDiff Topology
universe u
attribute [local instance] comparisonReal comparisonTower comparisonManifold chartsModule chartsTower

namespace Axes

section Affine

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Centered coordinates with a fixed dilation in the second factor. -/
def adjust (b : B) (z : F) (r : ℂ) (h : r ≠ 0) : (B × F) ≃ₜ (B × F) where
  toFun t := (b + t.1, z + r • t.2)
  invFun t := (t.1 - b, r⁻¹ • (t.2 - z))
  left_inv t := by simp [inv_smul_smul₀ h]
  right_inv t := by simp [smul_inv_smul₀ h,add_sub_cancel]
  continuous_toFun := continuous_const.add continuous_fst |>.prodMk
    (continuous_const.add (continuous_snd.const_smul _))
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    ((continuous_snd.sub continuous_const).const_smul _)

theorem forward (b : B) (z : F) (r : ℂ) (h : r ≠ 0) :
    ContDiff ℂ ∞ (adjust b z r h) :=
  (contDiff_const.add contDiff_fst).prodMk (contDiff_const.add (contDiff_snd.const_smul r))

theorem backward (b : B) (z : F) (r : ℂ) (h : r ≠ 0) :
    ContDiff ℂ ∞ (adjust b z r h).symm :=
  (contDiff_fst.sub contDiff_const).prodMk ((contDiff_snd.sub contDiff_const).const_smul r⁻¹)

theorem backward_axis (b : B) (z : F) (r : ℂ) (h : r ≠ 0) (t : B × F) (a : B) :
    D (B × F) (B × F) (adjust b z r h).symm t (a,0) = (a,0) := by
  have ht := ((hasFDerivAt_fst (𝕜 := ℝ) (p := t)).sub_const b).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := t)).sub_const z).const_smul r⁻¹)
  unfold D
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun w : B × F => (w.1 - b,r⁻¹ • (w.2 - z))) t (a,0) = _
  erw [ht.fderiv]
  simp

end Affine

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

local notation "B" => K.S.model
local notation "F" => L.Y.model
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "P₀" => monodromyBundle L

private theorem shrink (y : L.Y.carrier) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ v : F, ‖v‖ < 1 →
      chartAt F y y + r • v ∈ (chartAt F y).target := by
  let c := chartAt F y
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (c.open_target.mem_nhds (c.map_source (mem_chart_source F y)))
  refine ⟨r,Complex.ofReal_ne_zero.mpr hr.ne',fun v hv => h ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr hv

def radius (y : L.Y.carrier) := (shrink L y).choose

theorem radius_ne (y : L.Y.carrier) : radius L y ≠ 0 := (shrink L y).choose_spec.1

def path (x : X) := ((atlas K).chart_cover L x).choose

def baseChart (x : X) := chartAt B ((atlas K).project L x)

def origin (x : X) := baseChart L x ((atlas K).project L x)

/-- Center the base coordinates over one sheet, with the same open
unit ball in the fiber model for all indices. -/
def domain (x : X) : Opens (B × F) where
  carrier := ((fun b => origin L x + b) ⁻¹' ((baseChart L x).target ∩
    (baseChart L x).symm ⁻¹' (atlas K).sheet (path L x))) ×ˢ Metric.ball 0 1
  is_open' := (((baseChart L x).symm.isOpen_inter_preimage ((atlas K).sheet_open _)).preimage
    (continuous_const.add continuous_id)).prod Metric.isOpen_ball

def natural (x : X) (y : L.Y.carrier) :=
  (atlas K).localChart L (path L x) ((atlas K).project L x) y

def translation (x : X) (y : L.Y.carrier) :=
  adjust (origin L x) (chartAt F y y) (radius L y) (radius_ne L y)

def param (x : X) (y : L.Y.carrier) :=
  (translation L x y).toOpenPartialHomeomorph.trans (natural L x y).symm

theorem in_domain (x : X) (y : L.Y.carrier) {t : B × F} (ht : t ∈ domain L x) :
    t ∈ (param L x y).source := by
  have hv := (shrink L y).choose_spec.2 t.2 (by simpa [Metric.mem_ball] using ht.2)
  exact ⟨Set.mem_univ _,⟨ht.1.1,hv⟩,ht.1.2,Set.mem_univ _⟩

theorem smooth (x : X) (y : L.Y.carrier) :
    ContMDiffOn 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ (param L x y) (param L x y).source := by
  intro t ht
  have hu : translation L x y t ∈ (natural L x y).target := ht.2
  have hn : ContMDiffAt 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ (natural L x y).symm
      (translation L x y t) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      ((atlas K).localChart_mem L _ _ _)) hu
  have ha : ContMDiffAt 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ (translation L x y) t :=
    ((forward _ _ _ (radius_ne L y)).restrict_scalars ℝ).contMDiff.contMDiffAt
  exact (hn.comp t ha).contMDiffWithinAt

theorem smooth_inv (x : X) (y : L.Y.carrier) :
    ContMDiffOn 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ (param L x y).symm (param L x y).target := by
  intro q hq
  have hn : ContMDiffAt 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ (natural L x y) q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      ((atlas K).localChart_mem L _ _ _)) hq.1
  have ha : ContMDiffAt 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ (translation L x y).symm (natural L x y q) :=
    ((backward _ _ _ (radius_ne L y)).restrict_scalars ℝ).contMDiff.contMDiffAt
  exact (ha.comp q hn).contMDiffWithinAt

def family (x : X) : ChartFamily (B × F) X (domain L x) L.Y.carrier where
  p := param L x
  mem i _ := in_domain L x i
  smooth := smooth L x
  smooth_inv := smooth_inv L x

theorem holomorphic (x : X) (y : L.Y.carrier) {t : B × F} (ht : t ∈ domain L x) :
    MDifferentiableAt 𝓘(ℂ,B × F) 𝓘(ℂ,B × F) (param L x y) t := by
  have hu : translation L x y t ∈ (natural L x y).target := (in_domain L x y ht).2
  have hn : ContMDiffAt 𝓘(ℂ,B × F) 𝓘(ℂ,B × F) ∞ (natural L x y).symm (translation L x y t) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      ((atlas K).localChart_mem L _ _ _)) hu
  have ha : ContMDiffAt 𝓘(ℂ,B × F) 𝓘(ℂ,B × F) ∞ (translation L x y) t :=
    (forward _ _ _ (radius_ne L y)).contMDiff.contMDiffAt
  exact (hn.comp t ha).mdifferentiableAt (by simp)

theorem covered (x z : X) :
    (family L x).Covers z ↔
      (atlas K).project L z ∈ (atlas K).sheet (path L x) ∧
      (atlas K).project L z ∈ (baseChart L x).source := by
  constructor
  · rintro ⟨y,t,ht,rfl⟩
    have he : (param L x y) t ∈ (natural L x y).source :=
      ((param L x y).map_source (in_domain L x y ht)).1
    exact ⟨he.1,he.2.1⟩
  rintro ⟨h₁,h₂⟩
  let y := (atlas K).coord L (path L x) z
  let u := (atlas K).project L z
  let k := baseChart L x
  let b := origin L x
  have hz : z ∈ (natural L x y).source := ⟨h₁,h₂,mem_chart_source F y⟩
  refine ⟨y,(k u - b,0),?_,?_⟩
  · change (b + (k u - b) ∈ k.target ∧ k.symm (b + (k u - b)) ∈ (atlas K).sheet (path L x)) ∧
      (0 : F) ∈ Metric.ball 0 1
    rw [add_sub_cancel,k.left_inv h₂]
    exact ⟨⟨k.map_source h₂,h₁⟩,Metric.mem_ball_self zero_lt_one⟩
  · have he : translation L x y (k u - b,0) = natural L x y z := by
      change (b + (k u - b),chartAt F y y + radius L y • (0 : F)) = (k u,chartAt F y y)
      rw [add_sub_cancel,smul_zero,add_zero]
    exact (congrArg (natural L x y).symm he).trans ((natural L x y).left_inv hz)

theorem projection (x : X) (y : L.Y.carrier) {t : B × F} (ht : t ∈ domain L x) :
    baseChart L x ((atlas K).project L (param L x y t)) = origin L x + t.1 := by
  have hu : translation L x y t ∈ (natural L x y).target := (in_domain L x y ht).2
  exact congrArg Prod.fst ((natural L x y).right_inv hu)

theorem axis_id (r : K.S.carrier) (a : B) : axisCoord r a = a :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := r)) a

variable [Nonempty L.Y.carrier]

theorem adapt (x : X) (y : L.Y.carrier) (t : B × F) (ht : t ∈ domain L x) :
    chartAt B ((P₀).f x) ((P₀).f ((family L x).p y t)) =
      chartAt B ((P₀).f x) ((P₀).f x) + axisCoord ((P₀).f x) t.1 := by
  rw [axis_id]
  exact projection L x y ht

theorem region (x z : X) (hz : (family L x).Covers z) :
    (P₀).f z ∈ (chartAt B ((P₀).f x)).source := ((covered L x z).mp hz).2

theorem vertical (H : RealConnection B F (P₀).f) (x : X) (y : L.Y.carrier)
    (t : B × F) (ht : t ∈ domain L x) (v : F) :
    D (B × F) (B × F) ((family L x).p y) t (0,v) ∈
      verticalSpace B F (P₀).f ((family L x).p y t) := by
  let c := family L x
  let q := c.p y t
  let k := chartAt B ((P₀).f x)
  let w := D (B × F) (B × F) (c.p y) t (0,v)
  have he := GeometricData.push_projection (P := P₀) H ((P₀).f x) c
    (region L x) (adapt L x) y t ht w
  unfold w at he
  rw [c.dq_dp ht y,axis_id] at he
  have hq : (P₀).f q ∈ k.source := region L x _ (c.covers y ht)
  have ha : k.symm ∘ k =ᶠ[𝓝 ((P₀).f q)] id :=
    (k.open_source.eventually_mem hq).mono fun _ h => k.left_inv h
  have hb := ha.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hk := mdifferentiable_chart (I := 𝓘(ℝ,B)) ((P₀).f x)
  rw [mfderiv_comp _ (hk.symm.mdifferentiableAt (k.map_source hq))
    (hk.mdifferentiableAt hq),mfderiv_id] at hb
  let a := D (B × F) B (P₀).f q w
  have h₀ : D B B k ((P₀).f q) a = 0 := he
  have h₁ : D B B k.symm (k ((P₀).f q)) (D B B k ((P₀).f q) a) = a :=
    DFunLike.congr_fun hb a
  rw [h₀,map_zero] at h₁
  exact h₁.symm

/-- These charts work for any splitting of the holomorphic projection.
Only the vertical restriction of the induced almost complex structure
enters the coordinate condition. -/
def coordinates (H : RealConnection B F (P₀).f) (x : X) :
    AdaptedCoordinates (P := P₀) H x (domain L x) L.Y.carrier where
  charts := family L x
  center := (covered L x x).mpr ⟨((atlas K).chart_cover L x).choose_spec,mem_chart_source _ _⟩
  region := region L x
  saturated y hy z eq := by
    change (atlas K).project L z = (atlas K).project L y at eq
    rw [covered,eq]
    exact (covered L x y).mp hy
  adapt := adapt L x
  hol y t ht v := by
    let c := family L x
    let q := c.p y t
    let w : verticalSpace B F (P₀).f q :=
      ⟨D (B × F) (B × F) (c.p y) t (0,v),vertical L H x y t ht v⟩
    have hd := (complex_iff t ((c.forward ht y).mdifferentiableAt (by simp))).mp
      (holomorphic L x y ht) (0,v)
    have he : Complex.I • ((0,v) : B × F) = (0,Complex.I • v) := Prod.ext (smul_zero _) rfl
    rw [he] at hd
    exact hd.trans ((inducedJ P₀ H).vertical q w).symm

/-- In the rescaled charts the horizontal lifts of the monodromy
connection are exactly the constant base coordinate fields. -/
theorem flat_push (x : X) (y : L.Y.carrier) (t : B × F) (ht : t ∈ domain L x) (a : B) :
    (family L x).push (GeometricData.lifts (P := P₀) (realConnection L) ((P₀).f x)) a y t =
      (a,0) := by
  let q := param L x y t
  let e := natural L x y
  let h := translation L x y
  let v := baseAxis ((P₀).f x) (axisCoord ((P₀).f x) a) ((P₀).f q)
  have hq : q ∈ e.source := ((param L x y).map_source (in_domain L x y ht)).1
  have he : ContMDiffAt 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ e q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      ((atlas K).localChart_mem L _ _ _)) hq
  have hh : ContMDiffAt 𝓘(ℝ,B × F) 𝓘(ℝ,B × F) ∞ h.symm (e q) :=
    ((backward _ _ _ (radius_ne L y)).restrict_scalars ℝ).contMDiff.contMDiffAt
  have hc := mfderiv_comp q (hh.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have hl : D (B × F) (B × F) e q ((atlas K).horizontal L q v) =
      (D B B (baseChart L x) ((P₀).f q) v,0) :=
    (atlas K).chart_horizontal L _ _ _ hq v
  have hd : D B B (baseChart L x) ((P₀).f q) v = a :=
    (GeometricData.axis_derivative ((P₀).f x) ((P₀).f q) hq.2.1 _).trans (axis_id _ _)
  have hb : D (B × F) (B × F) h.symm (e q) (a,0) = (a,0) :=
    backward_axis _ _ _ (radius_ne L y) _ _
  rw [hd] at hl
  exact (DFunLike.congr_fun hc ((atlas K).horizontal L q v)).trans
    ((congrArg (D (B × F) (B × F) h.symm (e q)) hl).trans hb)

theorem flat (H : RealConnection B F (P₀).f) (x : X) :
    ∀ i t, t ∈ domain L x → ∀ a,
      ((coordinates L H x).charts.push
        (GeometricData.lifts (P := P₀) (realConnection L) ((P₀).f x)) a i t).2 = 0 :=
  fun i t ht a => congrArg Prod.snd (flat_push L x i t ht a)

/-- A saturated adapted family indexed by the entire reference fiber. -/
theorem exists_adapted (H : RealConnection B F (P₀).f) (x : X) :
    ∃ U : Opens (B × F), Nonempty (AdaptedCoordinates (P := P₀) H x U L.Y.carrier) :=
  ⟨domain L x,⟨coordinates L H x⟩⟩

end Axes
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
