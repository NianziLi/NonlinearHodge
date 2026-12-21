import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiFrame
import NonlinearBKNMorphism.Geometry.Subfibrations.CompleteKahler
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviCutoff

/-!
# Product coordinates for a Hermitian holomorphic vector bundle

The base patch is covered by a single holomorphic frame. The metric
squared norm in this frame is the quadratic form of a smooth positive
Gram matrix. We recover the projection and the squared norm as smooth
maps and identify their actual first and second derivatives.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Calabi

open Filter Set
open scoped Manifold ContDiff Topology

variable {B D V S T : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace T] [ChartedSpace D T]

local notation "IB" => 𝓘(ℝ,B)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,B × V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "JB" => 𝓘(ℂ,B)
local notation "JD" => 𝓘(ℂ,D)
local notation "JE" => 𝓘(ℂ,B × V)

set_option maxHeartbeats 850000

local instance completeModel : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

variable {p : T → S} {r : T → ℝ}

variable (B D V) in
/-- Holomorphic vector bundle coordinates and a reading of the Hermitian
squared norm. No global choice of frame is involved. -/
structure Frame (p : T → S) (r : T → ℝ) where
  base : OpenPartialHomeomorph S B
  total : OpenPartialHomeomorph T (B × V)
  source : total.source = p ⁻¹' base.source
  target : total.target = base.target ×ˢ univ
  first : ∀ t ∈ total.source, (total t).1 = base (p t)
  hol_base : ContMDiffOn JB JB ∞ base base.source
  hol_base_inv : ContMDiffOn JB JB ∞ base.symm base.target
  hol : ContMDiffOn JD JE ∞ total total.source
  hol_inv : ContMDiffOn JE JD ∞ total.symm total.target
  M : B → V →L[ℂ] V
  smooth : ∀ x ∈ base.target, ContDiffAt ℝ ∞ M x
  selfadjoint : ∀ x ∈ base.target, star (M x) = M x
  positive : ∀ x ∈ base.target, ∀ v : V, v ≠ 0 → 0 < (inner ℂ (M x v) v).re
  metric : ∀ t ∈ total.source, r t = radius M (total t)

namespace Frame
variable (e : Frame B D V p r)

/-- The upper curvature bound is evaluated on each base tangent and
each vector of the fibre, in the coordinates of the given chart. -/
def Upper (Ω : TwoForm B S) (c : ℝ) : Prop :=
  ∀ s ∈ e.base.source, ∀ ξ : TangentSpace IB s, ∀ v : V,
    curvature e.M (e.base s) (mfderiv IB IB e.base s ξ) v ≤
      c * diagonal (complexJ B S) Ω ⟨s,ξ⟩ * radius e.M (e.base s,v)

variable {t : T}

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem above (ht : t ∈ e.total.source) : p t ∈ e.base.source := by
  rwa [e.source] at ht

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem total_mem (ht : p t ∈ e.base.source) : t ∈ e.total.source := by
  rw [e.source]; exact ht

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem chart_hol (ht : t ∈ e.total.source) :
    ContMDiffAt JD JE ∞ e.total t :=
  e.hol.contMDiffAt (e.total.open_source.mem_nhds ht)

theorem chart_real (ht : t ∈ e.total.source) :
    ContMDiffAt ID IE ∞ e.total t :=
  smoothAt_of_complex (e.chart_hol ht)

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem projection_hol (ht : t ∈ e.total.source) : ContMDiffAt JD JB ∞ p t := by
  have hx : (e.total t).1 ∈ e.base.target := by
    rw [e.first _ ht]
    exact e.base.map_source (e.above ht)
  have hi := e.hol_base_inv.contMDiffAt (e.base.open_target.mem_nhds hx)
  have hf : ContMDiffAt JD JB ∞ (Prod.fst ∘ e.total) t :=
    contDiffAt_fst.comp_contMDiffAt (e.chart_hol ht)
  apply (hi.comp t hf).congr_of_eventuallyEq
  filter_upwards [e.total.open_source.eventually_mem ht] with y hy
  change p y = e.base.symm (e.total y).1
  rw [e.first _ hy,e.base.left_inv (e.above hy)]

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem metric_germ (ht : t ∈ e.total.source) : r =ᶠ[𝓝 t] radius e.M ∘ e.total :=
  (e.total.open_source.eventually_mem ht).mono fun y hy => e.metric y hy

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem gram_smooth (ht : t ∈ e.total.source) :
    ContDiffAt ℝ ∞ e.M (e.total t).1 :=
  e.smooth _ ((e.first _ ht).symm ▸ e.base.map_source (e.above ht))

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem radius_regular (ht : t ∈ e.total.source) :
    ContDiffAt ℝ ∞ (radius e.M) (e.total t) :=
  radius_smooth _ _ (e.gram_smooth ht) _

theorem smooth_norm (ht : t ∈ e.total.source) : ContMDiffAt ID IR ∞ r t :=
  ((e.radius_regular ht).comp_contMDiffAt (e.chart_real ht)).congr_of_eventuallyEq
    (e.metric_germ ht)

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem nonnegative (ht : t ∈ e.total.source) : 0 ≤ r t := by
  rw [e.metric _ ht]
  exact radius_nonneg _ _ (e.positive _ ((e.first _ ht).symm ▸ e.base.map_source (e.above ht))) _

def velocity (t : T) (v : D) : B × V := mfderiv ID IE e.total t v

theorem velocity_ne (ht : t ∈ e.total.source) (v : D) (hv : v ≠ 0) :
    e.velocity t v ≠ 0 := by
  have he : e.total.symm ∘ e.total =ᶠ[𝓝 t] id :=
    (e.total.open_source.eventually_mem ht).mono fun _ h => e.total.left_inv h
  have h := he.mfderiv_eq (I := ID) (I' := ID)
  have hi := e.hol_inv.contMDiffAt (e.total.open_target.mem_nhds (e.total.map_source ht))
  rw [mfderiv_comp t ((smoothAt_of_complex hi).mdifferentiableAt (by simp))
    ((e.chart_real ht).mdifferentiableAt (by simp)),mfderiv_id] at h
  intro hz
  have hz' : mfderiv ID IE e.total t v = 0 := hz
  have eq := DFunLike.congr_fun h v
  exact hv (eq.symm.trans ((congrArg (mfderiv IE ID e.total.symm (e.total t)) hz').trans
    (map_zero _)))

theorem velocity_fst (ht : t ∈ e.total.source) (v : D) :
    (e.velocity t v).1 = mfderiv IB IB e.base (p t) (mfderiv ID IB p t v) := by
  have he : Prod.fst ∘ e.total =ᶠ[𝓝 t] e.base ∘ p :=
    (e.total.open_source.eventually_mem ht).mono fun _ h => e.first _ h
  have h := he.mfderiv_eq (I := ID) (I' := IB)
  have hb := e.hol_base.contMDiffAt (e.base.open_source.mem_nhds (e.above ht))
  have hf : ContMDiffAt IE IB ∞ Prod.fst (e.total t) := contDiffAt_fst.contMDiffAt
  rw [mfderiv_comp t (hf.mdifferentiableAt (by simp))
      ((e.chart_real ht).mdifferentiableAt (by simp)),
    mfderiv_comp t ((smoothAt_of_complex hb).mdifferentiableAt (by simp))
      ((smoothAt_of_complex (e.projection_hol ht)).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,fderiv_fst] at h
  exact DFunLike.congr_fun h v

theorem norm_deriv (ht : t ∈ e.total.source) (v : D) :
    (show ℝ from mfderiv ID IR r t v) =
      fderiv ℝ (radius e.M) (e.total t) (e.velocity t v) := by
  have h := (e.metric_germ ht).mfderiv_eq (I := ID) (I' := IR)
  rw [mfderiv_comp t ((e.radius_regular ht).contMDiffAt.mdifferentiableAt (by simp))
    ((e.chart_real ht).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

theorem velocity_J (ht : t ∈ e.total.source) (v : D) :
    e.velocity t ((complexJ D T).J t v) = Complex.I • e.velocity t v :=
  complexJ_mfderiv ((e.chart_hol ht).mdifferentiableAt (by simp))
    ((e.chart_real ht).mdifferentiableAt (by simp)) v

theorem norm_levi [IsManifold JD ∞ T] (ht : t ∈ e.total.source) (v : D) :
    ddc D r t ![v,(complexJ D T).J t v] =
      levi (radius e.M) (e.total t) ![e.velocity t v,Complex.I • e.velocity t v] :=
  ddc_local_diag (e.metric_germ ht) (e.radius_regular ht) (e.chart_hol ht) (e.chart_real ht) v

theorem curvature_le {Ω : TwoForm B S} {c : ℝ} (h : e.Upper Ω c)
    (ht : t ∈ e.total.source) (v : D) :
    curvature e.M (e.total t).1 (e.velocity t v).1 (e.total t).2 ≤
      c * diagonal (complexJ B S) Ω ⟨p t,mfderiv ID IB p t v⟩ * r t := by
  rw [e.velocity_fst ht,e.metric t ht]
  have h' := h _ (e.above ht) (mfderiv ID IB p t v) (e.total t).2
  rw [← e.first _ ht] at h'
  exact h'

theorem vertical_ne (ht : t ∈ e.total.source) {v : D} (hv : v ≠ 0)
    (h : mfderiv ID IB p t v = 0) : (e.velocity t v).2 ≠ 0 := by
  intro he
  exact e.velocity_ne ht v hv (Prod.ext (by rw [e.velocity_fst ht,h,map_zero]; rfl) he)

end Frame

variable (B D V) in
/-- A Hermitian bundle metric specified in local holomorphic frames,
with one uniform upper bound on its Chern curvature. -/
def Bounded (p : T → S) (r : T → ℝ) (Ω : TwoForm B S) (c : ℝ) : Prop :=
  ∀ s : S, ∃ e : Frame B D V p r, s ∈ e.base.source ∧ e.Upper Ω c

namespace Bounded

variable {Ω : TwoForm B S} {c : ℝ} (h : Bounded B D V p r Ω c)

include h
omit [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem exists_frame (t : T) :
    ∃ e : Frame B D V p r, t ∈ e.total.source ∧ e.Upper Ω c := by
  obtain ⟨e,ht,hc⟩ := h (p t)
  exact ⟨e,e.total_mem ht,hc⟩

omit [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem hol : ContMDiff JD JB ∞ p := by
  intro t
  obtain ⟨e,ht,_⟩ := h.exists_frame t
  exact e.projection_hol ht

theorem smooth : ContMDiff ID IR ∞ r := by
  intro t
  obtain ⟨e,ht,_⟩ := h.exists_frame t
  exact e.smooth_norm ht

omit [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem nonneg (t : T) : 0 ≤ r t := by
  obtain ⟨e,ht,_⟩ := h.exists_frame t
  exact e.nonnegative ht

end Bounded
end NonlinearBKNMorphism.Subfibrations.Calabi
