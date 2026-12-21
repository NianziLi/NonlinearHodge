import NonlinearBKNMorphism.Analysis.HarmonicMaps.GeodesicVariationComparison
import NonlinearBKNMorphism.Analysis.HarmonicMaps.SmoothCompleteGeodesicFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete


def init (p : M) (v : E) : TM := ⟨p,v⟩

def exp (C : GeodesicallyComplete g) (p : M) (v : E) := C.endpoint (init p v)

def surface (C : GeodesicallyComplete g) (p : M) (v : ℝ → E) (u : Plane) :=
  C.ray (init p (v u.1)) u.2

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma smooth_init (p : M) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ (init (E := E) p) := by
  intro v
  let z := init p v
  let e := extChartAt 𝓘(ℝ,E).tangent z
  let i : E → E × E := fun w => (chartAt E p p,w)
  have he (w : E) : e (init p w) = i w := by
    change (chartAt E p p,tangentCoordChange 𝓘(ℝ,E) p p p w) = (chartAt E p p,w)
    rw [tangentCoordChange_self (mem_extChartAt_source p)]
  have hs (w : E) : init p w ∈ e.source := by
    change init p w ∈ (extChartAt 𝓘(ℝ,E).tangent z).source
    rw [extChartAt_source]
    exact ⟨mem_chart_source E p,mem_chart_source E p,mem_univ _⟩
  have hm : i v ∈ e.target := he v ▸ e.map_source (hs v)
  have hi : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E).tangent ∞ e.symm (i v) :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt ((isOpen_extChartAt_target z).mem_nhds hm)
  have hc : ContDiffAt ℝ ∞ i v := contDiffAt_const.prodMk contDiffAt_id
  apply (hi.comp v hc.contMDiffAt).congr_of_eventuallyEq
  exact Eventually.of_forall fun w => by rw [Function.comp_apply, ← he, e.left_inv (hs w)]

variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)
include h

lemma smooth_exp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (C.exp p) :=
  (C.smooth_endpoint h).comp (smooth_init p)

lemma vary (v : ℝ → E) {D : Set ℝ} (ho : IsOpen D)
    (hv : ContDiffOn ℝ ∞ v D) : Variation g (C.surface p v) D := by
  refine ⟨ho, ?_,fun s _ => (C.velocity h (init p (v s))).2⟩
  intro s hs t
  have hv' : ContDiffAt ℝ ∞ (fun a : Plane => v a.1) (s,t) :=
    (hv.contDiffAt (ho.mem_nhds hs)).comp (s,t) contDiffAt_fst
  have hu : ContMDiffAt 𝓘(ℝ,Plane) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E).tangent) ∞
      (fun a : Plane => (a.2, init p (v a.1))) (s,t) :=
    contDiffAt_snd.contMDiffAt.prodMk ((smooth_init p (v s)).comp (s,t) hv'.contMDiffAt)
  have hp : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E) ∞
      (fun z : TM => z.1) (C.flow t (init p (v s))) := by
    open Bundle FiberBundle VectorBundle in
      exact contMDiffAt_proj (IB := 𝓘(ℝ,E)) (F := E) (TangentSpace 𝓘(ℝ,E))
  have hr : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,E) ∞ (C.surface p v) (s,t) :=
    hp.comp (s,t) ((C.smooth h (t,init p (v s))).comp (s,t) hu)
  refine ⟨hr.continuousAt,?_⟩
  intro a ha
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a) (C.surface p v (s,t)) :=
    contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) ha
  exact contMDiffAt_iff_contDiffAt.mp (he.comp _ hr)

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete


variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma surface_zero (v : ℝ → E) (s : ℝ) : C.surface p v (s,0) = p := by
  change (C.flow 0 (init p (v s))).1 = p
  rw [C.start]
  rfl

include h

lemma initial_velocity (w : E) :
    HasDerivAt (chartAt E p ∘ C.ray (init p w)) w 0 := by
  have hr : Set.range 𝓘(ℝ,E) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y,rfl⟩
  have hi := (C.velocity h (init p w)).1 0 (mem_univ _)
  have hm : (C.flow 0 (init p w)).1 ∈ (extChartAt 𝓘(ℝ,E) p).source := by
    rw [C.start]
    exact mem_extChartAt_source p
  have hd := (hasMFDerivAt_iff_chart_velocity hr hi.continuousAt
    (C.flow 0 (init p w)).2).mp hi p hm
  simp only [C.start] at hd
  rw [C.start] at hd
  change HasDerivAt (chartAt E p ∘ C.ray (init p w))
    (tangentCoordChange 𝓘(ℝ,E) p p p w) 0 at hd
  rw [tangentCoordChange_self (mem_extChartAt_source p)] at hd
  exact hd

lemma dt_zero (v : ℝ → E) {D : Set ℝ} (ho : IsOpen D)
    (hv : ContDiffOn ℝ ∞ v D) {s : ℝ} (hs : s ∈ D) :
    dt (coord (C.surface p v) p) (s,0) = v s := by
  have hx := ((C.vary h p v ho hv).smooth s hs 0).2 p
    (by rw [C.surface_zero]; exact mem_chart_source E p)
  exact (along_t (hx.differentiableAt (by simp))).unique (C.initial_velocity h p (v s))

lemma mixed_zero (v : ℝ → E) {D : Set ℝ} (ho : IsOpen D)
    (hv : ContDiffOn ℝ ∞ v D) {s : ℝ} (hs : s ∈ D) :
    second g (C.surface p v) (s,0) = deriv v s := by
  let f := C.surface p v
  have V := C.vary h p v ho hv
  have hm : f (s,0) ∈ (chartAt E p).source := by
    rw [show f (s,0) = p from C.surface_zero p v s]
    exact mem_chart_source E p
  have hx : ContDiffAt ℝ ∞ (coord f p) (s,0) := (V.smooth s hs 0).2 p hm
  have hx' := smooth_partial hx T
  have ht : ds (dt (coord f p)) (s,0) = deriv v s := by
    symm
    apply HasDerivAt.deriv
    apply (along_s (hx'.differentiableAt (by simp))).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hs] with r hr
    exact (C.dt_zero h p v ho hv hr).symm
  have hs' : ds (coord f p) (s,0) = (0:E) := by
    apply (along_s (hx.differentiableAt (by simp))).unique
    apply (hasDerivAt_const s (chartAt E p p)).congr_of_eventuallyEq
    exact Eventually.of_forall fun r => by
      change chartAt E p (C.surface p v (r,0)) = chartAt E p p
      rw [C.surface_zero]
  unfold second
  rw [C.surface_zero,cross,ht,hs',map_zero]
  simp

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete


variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)
include h

lemma exp_coord_smooth {a : M} {x : E} (ha : C.exp p x ∈ (chartAt E a).source) :
    ContDiffAt ℝ ∞ (chartAt E a ∘ C.exp p) x := by
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a) (C.exp p x) :=
    contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) ha
  exact contMDiffAt_iff_contDiffAt.mp (he.comp x (C.smooth_exp h p x))

lemma surface_expands (v : ℝ → E) {D : Set ℝ} (ho : IsOpen D)
    (hv : ContDiffOn ℝ ∞ v D) {s : ℝ} (hs : s ∈ D)
    {a : M} (ha : C.exp p (v s) ∈ (chartAt E a).source) :
    let y := C.exp p (v s)
    let j := deriv (chartAt E a ∘ C.exp p ∘ v) s
    g p (deriv v s) (deriv v s) ≤ metricInChart g a (chartAt E a y) j j := by
  intro y j
  let f := C.surface p v
  let b := (s,(1:ℝ))
  have V := C.vary h p v ho hv
  have hj := V.jacobi h hs
  have hbds := jacobi_bounds h (T := 1) zero_lt_one
    (fun t _ => hj t (mem_univ t)) (initial_zero V hs (fun r _ => C.surface_zero p v r))
  simp only [one_pow,one_mul,C.surface_zero,C.mixed_zero h p v ho hv hs] at hbds
  have hreg := V.smooth s hs 1
  have hj' : j = ds (coord f a) b :=
    (along_s ((hreg.2 a ha).differentiableAt (by simp))).deriv
  have hch : tangentCoordChange 𝓘(ℝ,E) y a y (first f S b) = j :=
    (first_in hreg ha S).trans hj'.symm
  have hle : tangentCoordChange 𝓘(ℝ,E) a y y j = first f S b := by
    rw [← hch]
    exact chartTransition_leftInverse (mem_chart_source E y) ha _
  rw [metricInChart_apply g ha,hle]
  exact hbds.1

theorem exp_expands {a : M} {x : E} (ha : C.exp p x ∈ (chartAt E a).source) (w : E) :
    let y := C.exp p x
    let j := fderiv ℝ (chartAt E a ∘ C.exp p) x w
    g p w w ≤ metricInChart g a (chartAt E a y) j j := by
  let v : ℝ → E := fun t => x + t • w
  have h0 : v 0 = x := by simp [v]
  have hv : ContDiff ℝ ∞ v := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd : HasDerivAt v w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have hm : C.exp p (v 0) ∈ (chartAt E a).source := by rwa [h0]
  have he := C.surface_expands h p v isOpen_univ hv.contDiffOn (mem_univ 0) hm
  have hx := (C.exp_coord_smooth h p hm).differentiableAt (by simp)
  have hc : HasDerivAt (chartAt E a ∘ C.exp p ∘ v)
      (fderiv ℝ (chartAt E a ∘ C.exp p) (v 0) w) 0 :=
    hx.hasFDerivAt.comp_hasDerivAt _ hd
  simpa only [hd.deriv,hc.deriv,h0] using he

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete


lemma local_inverse {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {f : A → A} {x : A}
    (hf : ContDiffAt ℝ ∞ f x)
    (hk : ∀ u, fderiv ℝ f x u = 0 → u = 0) :
    ∃ e : OpenPartialHomeomorph A A,
      (e : A → A) = f ∧ x ∈ e.source ∧ ContDiffAt ℝ ∞ e.symm (f x) := by
  have : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  let D := fderiv ℝ f x
  have hker : D.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr hk
  have hran : D.toLinearMap.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
  let e := ContinuousLinearEquiv.ofBijective D hker hran
  have hD : HasFDerivAt f (e : A →L[ℝ] A) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  exact ⟨hf.toOpenPartialHomeomorph f hD hn,rfl,
    hf.mem_toOpenPartialHomeomorph_source hD hn,hf.to_localInverse hD hn⟩

variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)
include h

lemma exp_kernel {a : M} {x : E} (ha : C.exp p x ∈ (chartAt E a).source) :
    ∀ w, fderiv ℝ (chartAt E a ∘ C.exp p) x w = 0 → w = 0 := by
  intro w hw
  by_contra hn
  have he := C.exp_expands h p ha w
  simp only [hw,map_zero] at he
  exact (h.pos p w hn).not_ge he

theorem local_exp : IsLocalHomeomorph (C.exp p) := by
  apply IsLocalHomeomorph.mk
  intro x
  let a := C.exp p x
  let b := chartAt E a
  have ha : C.exp p x ∈ (chartAt E a).source := mem_chart_source E a
  obtain ⟨e,he,hs,_⟩ :=
    local_inverse (C.exp_coord_smooth h p ha) (C.exp_kernel h p ha)
  let D := C.exp p ⁻¹' b.source
  have hD : IsOpen D := b.open_source.preimage (C.smooth_exp h p).continuous
  have hm : x ∈ (e.trans b.symm).source := by
    refine ⟨hs,?_⟩
    change e x ∈ b.target
    rw [he]
    exact b.map_source ha
  refine ⟨(e.trans b.symm).restr D,⟨hm,hD.interior_eq.symm ▸ (show x ∈ D from ha)⟩,?_⟩
  intro y hy
  change C.exp p y = b.symm (e y)
  rw [he]
  exact (b.left_inv (interior_subset (s := D) hy.2)).symm

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end
