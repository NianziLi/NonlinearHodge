import NonlinearBKNMorphism.Analysis.HarmonicMaps.RiemannianJacobiComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps
namespace Hadamard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

abbrev Plane := ℝ × ℝ
def S : Plane := (1,0)
def T : Plane := (0,1)
def partialD (x : Plane → E) (e p : Plane) : E := fderiv ℝ x p e
abbrev ds (x : Plane → E) := partialD x S
abbrev dt (x : Plane → E) := partialD x T

lemma smooth_partial {x : Plane → E} {p : Plane} (hx : ContDiffAt ℝ ∞ x p)
    (e : Plane) : ContDiffAt ℝ ∞ (partialD x e) p :=
  (hx.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma mixed {x : Plane → E} {p : Plane} (hx : ContDiffAt ℝ ∞ x p)
    (u v : Plane) : partialD (partialD x v) u p = partialD (partialD x u) v p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ x) p :=
    (hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h (a b : Plane) : partialD (partialD x b) a p = fderiv ℝ (fderiv ℝ x) p a b := by
    unfold partialD
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const b p)).fderiv]
    simp
  rw [h,h]
  exact hx.isSymmSndFDerivAt (by simp) u v

lemma along_s {x : Plane → E} {s t : ℝ} (hx : DifferentiableAt ℝ x (s,t)) :
    HasDerivAt (fun r => x (r,t)) (ds x (s,t)) s := by
  have hp : HasDerivAt (fun r : ℝ => (r,t)) S s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  exact hx.hasFDerivAt.comp_hasDerivAt s hp

lemma along_t {x : Plane → E} {s t : ℝ} (hx : DifferentiableAt ℝ x (s,t)) :
    HasDerivAt (fun r => x (s,r)) (dt x (s,t)) t := by
  have hp : HasDerivAt (fun r : ℝ => (s,r)) T t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  exact hx.hasFDerivAt.comp_hasDerivAt t hp

abbrev Christ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] E

def cross (Γ : Christ E) (x : Plane → E) (p : Plane) : E :=
  ds (dt x) p + Γ (x p) (ds x p) (dt x p)

lemma linearized {Γ : Christ E} {x : Plane → E} {s t : ℝ}
    (hx : ContDiffAt ℝ ∞ x (s,t))
    (hc : DifferentiableAt ℝ Γ (x (s,t)))
    (ho : ∀ᶠ p in 𝓝 (s,t), dt (dt x) p = -(Γ (x p) (dt x p) (dt x p))) :
    ds (dt (dt x)) (s,t) =
      -(fderiv ℝ Γ (x (s,t)) (ds x (s,t)) (dt x (s,t)) (dt x (s,t)) +
      Γ (x (s,t)) (ds (dt x) (s,t)) (dt x (s,t)) +
      Γ (x (s,t)) (dt x (s,t)) (ds (dt x) (s,t))) := by
  have hu := along_s ((smooth_partial hx T).differentiableAt (by simp))
  have hΓ : HasDerivAt (fun r => Γ (x (r,t)))
      (fderiv ℝ Γ (x (s,t)) (ds x (s,t))) s :=
    HasFDerivAt.comp_hasDerivAt (l := Γ) (f := fun r : ℝ => x (r,t)) s
      hc.hasFDerivAt (along_s (hx.differentiableAt (by simp)))
  have h := ((hΓ.clm_apply hu).clm_apply hu).neg
  apply (along_s ((smooth_partial (smooth_partial hx T) T).differentiableAt (by simp))).unique
  apply h.congr_of_eventuallyEq
  exact (show ContinuousAt (fun r : ℝ => (r,t)) s from
    continuousAt_id.prodMk continuousAt_const).eventually ho

/-- The variational field of a freely varied geodesic obeys the
Jacobi equation. This computation differentiates the geodesic equation,
including its two velocity slots and its dependence on the base point. -/
theorem cross_rule {Γ : Christ E} {x : Plane → E} {s t : ℝ}
    (hx : ContDiffAt ℝ ∞ x (s,t))
    (hc : DifferentiableAt ℝ Γ (x (s,t)))
    (ho : ∀ᶠ p in 𝓝 (s,t), dt (dt x) p = -(Γ (x p) (dt x p) (dt x p))) :
    HasDerivAt (fun r => cross Γ x (s,r))
      (-radialCurvatureInChart Γ (x (s,t)) (ds x (s,t)) (dt x (s,t)) -
        Γ (x (s,t)) (dt x (s,t)) (cross Γ x (s,t))) t := by
  have hΓ : HasDerivAt (fun r => Γ (x (s,r)))
      (fderiv ℝ Γ (x (s,t)) (dt x (s,t))) t :=
    HasFDerivAt.comp_hasDerivAt (l := Γ) (f := fun r : ℝ => x (s,r)) t
      hc.hasFDerivAt (along_t (hx.differentiableAt (by simp)))
  have hU := along_t ((smooth_partial hx T).differentiableAt (by simp))
  have hJ := along_t ((smooth_partial hx S).differentiableAt (by simp))
  have hW := along_t ((smooth_partial (smooth_partial hx T) S).differentiableAt (by simp))
  have he := hW.add ((hΓ.clm_apply hJ).clm_apply hU)
  have h1 : dt (ds (dt x)) (s,t) = ds (dt (dt x)) (s,t) :=
    mixed (smooth_partial hx T) T S
  have h2 : dt (ds x) (s,t) = ds (dt x) (s,t) := mixed hx T S
  rw [h1,h2,linearized hx hc ho,ho.self_of_nhds] at he
  convert he using 1
  · rfl
  simp only [cross,radialCurvatureInChart,ds,dt,map_add,map_neg,add_apply]
  abel

end Hadamard
end ComplexFiberBundle.Analysis.HarmonicMaps
end


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps
namespace Hadamard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2400000

lemma mixedKoszul {g h : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ Γ' : Christ E}
    {f : E → E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (f x))
    (hf : ContDiffAt ℝ ∞ f x)
    (he : ∀ᶠ y in 𝓝 x, ∀ a b : E,
      g y a b = h (f y) (fderiv ℝ f y a) (fderiv ℝ f y b))
    (hs : ∀ a b : E, h (f x) a b = h (f x) b a)
    (hi : Function.Injective (h (f x))) (ho : Function.Surjective (fderiv ℝ f x))
    (hc : IsMetricChristoffelAt g Γ x) (hc' : IsMetricChristoffelAt h Γ' (f x))
    (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v + Γ' (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) =
      fderiv ℝ f x (Γ x u v) := by
  apply hi
  ext w
  obtain ⟨w,rfl⟩ := ho w
  have hf' := hf.differentiableAt (by simp)
  have hf'' := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 := hf.isSymmSndFDerivAt (by simp)
  rw [map_add,add_apply,← he.self_of_nhds (Γ x u v) w,
    hc u v w,hc' (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w)]
  rw [metricDerivative_change hg hh hf' hf'' he u v w,
    metricDerivative_change hg hh hf' hf'' he v u w,
    metricDerivative_change hg hh hf' hf'' he w u v,h2 v u,h2 w u,h2 w v,
    hs (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w)]
  ring

lemma cross_transform {Γ Γ' : Christ E}
    {x y : Plane → E} {p : Plane} {f : E → E}
    (hx : ContDiffAt ℝ ∞ x p) (hf : ContDiffAt ℝ ∞ f (x p))
    (hy : y =ᶠ[𝓝 p] f ∘ x)
    (hC : ∀ u v, fderiv ℝ (fderiv ℝ f) (x p) u v +
      Γ' (f (x p)) (fderiv ℝ f (x p) u) (fderiv ℝ f (x p) v) =
      fderiv ℝ f (x p) (Γ (x p) u v)) :
    cross Γ' y p = fderiv ℝ f (x p) (cross Γ x p) := by
  have hx' : ∀ᶠ w in 𝓝 p, DifferentiableAt ℝ x w :=
    ((hx.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt_one
  have hf' : ∀ᶠ w in 𝓝 (x p), DifferentiableAt ℝ f w :=
    ((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt_one
  have hd (u : Plane) : partialD y u =ᶠ[𝓝 p] fun w => fderiv ℝ f (x w) (partialD x u w) := by
    filter_upwards [hy.eventuallyEq_nhds,hx',hx.continuousAt.eventually hf'] with w he h1 h2
    rw [partialD,he.fderiv_eq,fderiv_comp w h2 h1]
    rfl
  have hdf := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dc := hdf.hasFDerivAt.comp p (hx.differentiableAt (by simp)).hasFDerivAt
  have du := ((smooth_partial hx T).differentiableAt (by simp)).hasFDerivAt
  have hder := (dc.clm_apply du).congr_of_eventuallyEq (hd T)
  have h1 : ds (dt y) p = fderiv ℝ f (x p) (ds (dt x) p) +
      fderiv ℝ (fderiv ℝ f) (x p) (ds x p) (dt x p) := by
    unfold ds partialD
    rw [hder.fderiv]
    rfl
  rw [cross,cross,h1]
  simp only [ds,dt,(hd S).eq_of_nhds,(hd T).eq_of_nhds,hy.eq_of_nhds,
    Function.comp_apply,add_assoc,hC,map_add]

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : M → E →L[ℝ] E →L[ℝ] ℝ}

abbrev symbols (g : M → E →L[ℝ] E →L[ℝ] ℝ) (a : M) :=
  metricChristoffel (metricInChart g a)

def coord (f : Plane → M) (a : M) : Plane → E := chartAt E a ∘ f

/- Global vectors are stored in the tangent coordinates at f(p). -/
def first (f : Plane → M) (e p : Plane) : E :=
  partialD (coord (E := E) f (f p)) e p

def second (g : M → E →L[ℝ] E →L[ℝ] ℝ) (f : Plane → M) (p : Plane) : E :=
  cross (symbols g (f p)) (coord f (f p)) p

/-- Smooth two-parameter map near p, described in any target chart. -/
def Regular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (f : Plane → M) (p : Plane) : Prop :=
  ContinuousAt f p ∧ ∀ a : M, f p ∈ (chartAt E a).source →
    ContDiffAt ℝ ∞ (chartAt E a ∘ f) p

variable {f : Plane → M} {p : Plane} {a : M}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
lemma transition {b : M} (hc : ContinuousAt f p)
    (ha : f p ∈ (chartAt E a).source) :
    coord (E := E) f b =ᶠ[𝓝 p] (chartAt E b ∘ (chartAt E a).symm) ∘ coord f a := by
  filter_upwards [hc.eventually ((chartAt E a).open_source.eventually_mem ha)] with u hu
  simp only [coord,Function.comp_apply,(chartAt E a).left_inv hu]

omit [FiniteDimensional ℝ E] in
lemma first_in (h : Regular E f p) (ha : f p ∈ (chartAt E a).source) (e : Plane) :
    tangentCoordChange 𝓘(ℝ, E) (f p) a (f p) (first f e p) = partialD (coord f a) e p := by
  have hb := mem_chart_source E (f p)
  have hd := (h.2 (f p) hb).differentiableAt (by simp)
  have hh := ((chartChange_hasFDerivAt hb ha).comp p hd.hasFDerivAt).congr_of_eventuallyEq
    (transition (b := a) h.1 hb)
  rw [partialD,hh.fderiv]
  rfl

lemma NPC.symbol_at (h : NPC g) {r : M} (ha : r ∈ (chartAt E a).source) :
    IsMetricChristoffelAt (metricInChart g a) (symbols g a) (chartAt E a r) :=
  isMetricChristoffelAt_metricChristoffel (metricInChart_isInvertible g h.pos ha)

omit [FiniteDimensional ℝ E] in
lemma NPC.symm_in (h : NPC g) {r : M} (ha : r ∈ (chartAt E a).source) (u v : E) :
    metricInChart g a (chartAt E a r) u v = metricInChart g a (chartAt E a r) v u := by
  rw [metricInChart_apply g ha,metricInChart_apply g ha]
  exact h.symm _ _ _

lemma NPC.mixed_change (h : NPC g) {r b : M}
    (ha : r ∈ (chartAt E a).source) (hb : r ∈ (chartAt E b).source) :
    let F := chartAt E b ∘ (chartAt E a).symm
    let x := chartAt E a r
    ∀ u v, fderiv ℝ (fderiv ℝ F) x u v +
      symbols g b (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) =
      fderiv ℝ F x (symbols g a x u v) := by
  intro F x
  have he : (chartAt E b ∘ (chartAt E a).symm) (chartAt E a r) = chartAt E b r := by rw [Function.comp_apply,(chartAt E a).left_inv ha]
  have hs : Function.Surjective (fderiv ℝ F x) := by
    rw [(chartChange_hasFDerivAt ha hb).fderiv]
    exact (chartTransition_leftInverse hb ha).surjective
  apply mixedKoszul ((h.smooth a r ha).differentiableAt (by simp)) _
    (contDiffAt_chartTransition ha hb) (metricInChart_change g ha hb)
    _ _ hs (h.symbol_at ha)
  · rw [he]
    exact h.symbol_at hb
  · rw [he]
    exact (h.smooth b r hb).differentiableAt (by simp)
  · rw [he]
    exact h.symm_in hb
  · rw [he]
    exact metricInChart_injective g h.pos hb

lemma NPC.second_in (h : NPC g) (hf : Regular E f p)
    (ha : f p ∈ (chartAt E a).source) :
    tangentCoordChange 𝓘(ℝ, E) (f p) a (f p) (second g f p) =
      cross (symbols g a) (coord f a) p := by
  have hb := mem_chart_source E (f p)
  rw [← (chartChange_hasFDerivAt hb ha).fderiv]
  exact (cross_transform (hf.2 _ hb) (contDiffAt_chartTransition hb ha)
    (transition hf.1 hb) (h.mixed_change hb ha)).symm

end Hadamard
end ComplexFiberBundle.Analysis.HarmonicMaps
end


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps
namespace Hadamard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2400000

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : M → E →L[ℝ] E →L[ℝ] ℝ}

variable {f : Plane → M} {D : Set ℝ} {s t : ℝ} {a : M}

lemma NPC.torsion (h : NPC g) {r : M} (ha : r ∈ (chartAt E a).source) (u v : E) :
    symbols g a (chartAt E a r) u v = symbols g a (chartAt E a r) v u := by
  let G := metricInChart g a
  let x := chartAt E a r
  have et : (fun y => G y u v) =ᶠ[𝓝 x] fun y => G y v u := by
    filter_upwards [(chartAt E a).open_target.mem_nhds ((chartAt E a).map_source ha)] with y hy
    have hs := h.symm_in ((chartAt E a).map_target hy) u v
    rwa [(chartAt E a).right_inv hy] at hs
  have hg : DifferentiableAt ℝ G x := (h.smooth _ _ ha).differentiableAt (by simp)
  have hd := hg.hasFDerivAt
  have h1 := (hd.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have h2 := (hd.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const u x)
  apply metricInChart_injective g h.pos ha
  ext w
  have he : fderiv ℝ G x w u v = fderiv ℝ G x w v u := by
    simpa using congrArg (fun A : E →L[ℝ] ℝ => A w) (h1.unique (h2.congr_of_eventuallyEq et))
  rw [h.symbol_at ha u v w,h.symbol_at ha v u w,add_comm]
  exact congrArg (fun c => (fderiv ℝ G x v u w + fderiv ℝ G x u v w - c) / 2) he

/-- A smooth family in an arbitrary open variation parameter. The time
variable runs through the complete geodesic. -/
structure Variation (g : M → E →L[ℝ] E →L[ℝ] ℝ) (f : Plane → M) (D : Set ℝ) : Prop where
  openD : IsOpen D
  smooth : ∀ s ∈ D, ∀ t, Regular E f (s,t)
  geo : ∀ s ∈ D, IsMetricGeodesicOn g (fun t => f (s,t)) univ

omit [FiniteDimensional ℝ E] in
lemma Variation.nearby (v : Variation g f D) (hs : s ∈ D)
    (ha : f (s,t) ∈ (chartAt E a).source) :
    ∀ᶠ p in 𝓝 (s,t), p.1 ∈ D ∧ f p ∈ (chartAt E a).source := by
  have he : ∀ᶠ p in 𝓝 (s,t), p.1 ∈ D :=
    continuousAt_fst (v.openD.mem_nhds hs)
  exact he.and ((v.smooth s hs t).1.eventually ((chartAt E a).open_source.eventually_mem ha))

omit [FiniteDimensional ℝ E] in
lemma Variation.ode (v : Variation g f D) (hs : s ∈ D)
    (ha : f (s,t) ∈ (chartAt E a).source) :
    dt (dt (coord f a)) (s,t) =
      -(symbols g a (coord f a (s,t)) (dt (coord f a) (s,t)) (dt (coord f a) (s,t))) := by
  let x := coord (E := E) f a
  let c := fun r : ℝ => f (s,r)
  have hc : Tendsto (fun r => (s,r)) (𝓝 t) (𝓝 (s,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hu : deriv (chartAt E a ∘ c) =ᶠ[𝓝 t] fun r => dt x (s,r) := by
    filter_upwards [hc.eventually (v.nearby hs ha)] with r hr
    exact (along_t (((v.smooth s hs r).2 a hr.2).differentiableAt (by simp))).deriv
  have h1 := (v.geo s hs).2 t (mem_univ t) a ha
  change HasDerivAt (deriv (chartAt E a ∘ c))
    (-(symbols g a (x (s,t)) (deriv (chartAt E a ∘ c) t) (deriv (chartAt E a ∘ c) t))) t at h1
  rw [hu.eq_of_nhds] at h1
  exact (along_t ((smooth_partial ((v.smooth s hs t).2 a ha) T).differentiableAt
    (by simp))).unique (h1.congr_of_eventuallyEq hu.symm)

theorem Variation.jacobi (v : Variation g f D) (h : NPC g) (hs : s ∈ D) :
    IsJacobiPairOn g (fun r => f (s,r)) (fun r => first f S (s,r))
      (fun r => second g f (s,r)) univ := by
  intro t _
  have hv := v.smooth s hs t
  have hc : ContinuousAt (fun r => (s,r)) t := continuousAt_const.prodMk continuousAt_id
  refine ⟨hv.1.comp hc,?_⟩
  intro a ha
  let x := coord (E := E) f a
  let c := fun r : ℝ => f (s,r)
  let j := fieldAlongInChart (E := E) c a (fun r => first f S (s,r))
  let w := fieldAlongInChart c a (fun r => second g f (s,r))
  let Γ := symbols g a
  have hx : ContDiffAt ℝ ∞ x (s,t) := hv.2 a ha
  have hn := hc.eventually (v.nearby hs ha)
  have hj : j =ᶠ[𝓝 t] fun r => ds x (s,r) := by
    filter_upwards [hn] with r hr
    exact first_in (v.smooth s hs r) hr.2 S
  have hw : w =ᶠ[𝓝 t] fun r => cross Γ x (s,r) := by
    filter_upwards [hn] with r hr
    exact h.second_in (v.smooth s hs r) hr.2
  have ho : ∀ᶠ p in 𝓝 (s,t), dt (dt x) p = -(Γ (x p) (dt x p) (dt x p)) := by
    filter_upwards [v.nearby hs ha] with p hp
    exact v.ode hp.1 hp.2
  have hg : DifferentiableAt ℝ Γ (x (s,t)) :=
    (contDiffAt_metricChristoffel (h.smooth _ _ ha)
      (metricInChart_isInvertible g h.pos ha)).differentiableAt (by simp)
  refine ⟨dt x (s,t),along_t (hx.differentiableAt (by simp)),?_,?_⟩
  · change HasDerivAt j (w t - Γ (x (s,t)) (dt x (s,t)) (j t)) t
    rw [hw.eq_of_nhds,hj.eq_of_nhds,cross,
      show Γ (x (s,t)) (ds x (s,t)) (dt x (s,t)) =
          Γ (x (s,t)) (dt x (s,t)) (ds x (s,t)) from h.torsion ha _ _,
      add_sub_cancel_right,
      show ds (dt x) (s,t) = dt (ds x) (s,t) from mixed hx S T]
    exact (along_t ((smooth_partial hx S).differentiableAt (by simp))).congr_of_eventuallyEq hj
  · change HasDerivAt w (-radialCurvatureInChart Γ (x (s,t)) (j t) (dt x (s,t)) -
        Γ (x (s,t)) (dt x (s,t)) (w t)) t
    rw [hj.eq_of_nhds,hw.eq_of_nhds]
    exact (cross_rule hx hg ho).congr_of_eventuallyEq hw

end Hadamard
end ComplexFiberBundle.Analysis.HarmonicMaps
end


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps
namespace Hadamard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2400000

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : M → E →L[ℝ] E →L[ℝ] ℝ}

variable {f : Plane → M} {D : Set ℝ} {s t : ℝ} {a : M}

def pair (g : M → E →L[ℝ] E →L[ℝ] ℝ) (f : Plane → M)
    (e e' p : Plane) := g (f p) (first f e p) (first f e' p)

def power (g : M → E →L[ℝ] E →L[ℝ] ℝ) (f : Plane → M) (s t : ℝ) :=
  pair g f T T (s,t) / 2

omit [FiniteDimensional ℝ E] in
lemma pair_in {p : Plane} (h : Regular E f p)
    (ha : f p ∈ (chartAt E a).source) (g : M → E →L[ℝ] E →L[ℝ] ℝ) (e e' : Plane) :
    pair g f e e' p =
      metricInChart g a (coord f a p) (partialD (coord f a) e p) (partialD (coord f a) e' p) := by
  rw [← first_in h ha e,← first_in h ha e']
  exact (metricInChart_fieldAlong g (fun _ => f p) a (fun _ => first f e p)
    (fun _ => first f e' p) (s := 0) ha).symm

variable (v : Variation g f D) (h : NPC g)
include v h

theorem speed_constant (hs : s ∈ D) (t : ℝ) : power g f s t = power g f s 0 := by
  have hd (r : ℝ) : HasDerivAt (power g f s) 0 r := by
    let a := f (s,r)
    have ha := mem_chart_source E a
    have hw := geodesicSpeedSq_hasDerivAt g h.symm h.pos h.smooth isOpen_univ
      (v.geo s hs) (mem_univ r) a ha
    have hh := hw.div_const 2
    rw [zero_div] at hh
    apply hh.congr_of_eventuallyEq
    have hc : ContinuousAt (fun w => (s,w)) r := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (v.nearby hs ha)] with u hu
    have h₁ := v.smooth s hs u
    rw [power,pair_in h₁ hu.2]
    have h₂ := (along_t ((h₁.2 _ hu.2).differentiableAt (by simp))).deriv
    change deriv (chartAt E a ∘ fun x => f (s,x)) u = _ at h₂
    rw [h₂]
    rfl
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0

lemma cross_pair (hs : s ∈ D) {t : ℝ} (ha : f (s,t) ∈ (chartAt E a).source) (e : Plane) :
    let x := coord (E := E) f a
    metricInChart g a (x (s,t)) (cross (symbols g a) x (s,t)) (partialD x e (s,t)) =
      g (f (s,t)) (second g f (s,t)) (first f e (s,t)) := by
  intro x
  rw [show cross (symbols g a) x (s,t) = _ from (h.second_in (v.smooth s hs t) ha).symm,
    show partialD x e (s,t) = _ from (first_in (v.smooth s hs t) ha e).symm]
  exact metricInChart_fieldAlong g (fun _ => f (s,t)) a
    (fun _ => second g f (s,t)) (fun _ => first f e (s,t)) (s := 0) ha

lemma power_derivative (hs : s ∈ D) (t : ℝ) :
    HasDerivAt (fun r => power g f r t)
      (g (f (s,t)) (second g f (s,t)) (first f T (s,t))) s := by
  let a := f (s,t)
  let x := coord (E := E) f a
  have ha := mem_chart_source E a
  have hx : ContDiffAt ℝ ∞ x (s,t) := (v.smooth s hs t).2 _ ha
  have hd := hasDerivAt_metricSquare (G := metricInChart g a) (Γ := symbols g a)
    (x := fun r => x (r,t)) (V := fun r => dt x (r,t))
    (h.symm_in ha) ((h.smooth _ _ ha).differentiableAt (by simp)) (h.symbol_at ha)
    (along_s (hx.differentiableAt (by simp)))
    (along_s ((smooth_partial hx T).differentiableAt (by simp)))
  have hh := hd.div_const 2
  change HasDerivAt (fun r => metricInChart g a (x (r,t)) (dt x (r,t)) (dt x (r,t)) / 2)
    (2 * metricInChart g a (x (s,t)) (cross (symbols g a) x (s,t)) (dt x (s,t)) / 2) s at hh
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  rw [← cross_pair v h hs ha T]
  apply hh.congr_of_eventuallyEq
  have hc : ContinuousAt (fun w => (w,t)) s := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.eventually (v.nearby hs ha)] with u hu
  rw [power,pair_in (v.smooth u hu.1 t) hu.2]

lemma momentum_derivative (hs : s ∈ D) (t : ℝ) :
    HasDerivAt (fun r => pair g f S T (s,r))
      (g (f (s,t)) (second g f (s,t)) (first f T (s,t))) t := by
  let a := f (s,t)
  let x := coord (E := E) f a
  let Γ := symbols g a
  have ha := mem_chart_source E a
  have hx : ContDiffAt ℝ ∞ x (s,t) := (v.smooth s hs t).2 _ ha
  have hc : ContinuousAt (fun r => (s,r)) t := continuousAt_const.prodMk continuousAt_id
  have hs' : ∀ᶠ r in 𝓝 t, ∀ y z, metricInChart g a (x (s,r)) y z =
      metricInChart g a (x (s,r)) z y := by
    filter_upwards [hc.eventually (v.nearby hs ha)] with r hr
    exact h.symm_in hr.2
  have hJ : HasDerivAt (fun r => ds x (s,r))
      (cross Γ x (s,t) - Γ (x (s,t)) (dt x (s,t)) (ds x (s,t))) t := by
    rw [cross,show Γ (x (s,t)) (ds x (s,t)) (dt x (s,t)) =
        Γ (x (s,t)) (dt x (s,t)) (ds x (s,t)) from h.torsion ha _ _,
      add_sub_cancel_right, show ds (dt x) (s,t) = dt (ds x) (s,t) from mixed hx S T]
    exact along_t ((smooth_partial hx S).differentiableAt (by simp))
  have hU : HasDerivAt (fun r => dt x (s,r))
      (0 - Γ (x (s,t)) (dt x (s,t)) (dt x (s,t))) t := by
    rw [zero_sub,← show dt (dt x) (s,t) = _ from v.ode hs ha]
    exact along_t ((smooth_partial hx T).differentiableAt (by simp))
  have hd := hasDerivAt_metricPair (G := metricInChart g a) (Γ := Γ)
    (x := fun r => x (s,r)) (V := fun r => ds x (s,r)) (W := fun r => dt x (s,r))
    (a := cross Γ x (s,t)) (b := 0) hs' ((h.smooth _ _ ha).differentiableAt (by simp))
    (h.symbol_at ha) (along_t (hx.differentiableAt (by simp))) hJ hU
  rw [map_zero,add_zero] at hd
  rw [← cross_pair v h hs ha T]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.eventually (v.nearby hs ha)] with r hr
  exact pair_in (v.smooth _ hr.1 r) hr.2 g S T

/-- First variation at time one. The endpoint velocity is not required
to be radial, and the family may contain stationary geodesics. -/
theorem first_variation (hs : s ∈ D) :
    HasDerivAt (fun r => power g f r 0)
      (pair g f S T (s,1) - pair g f S T (s,0)) s := by
  let k := deriv (fun r => power g f r 0) s
  have hk (t : ℝ) : g (f (s,t)) (second g f (s,t)) (first f T (s,t)) = k := by
    have he : (fun r => power g f r 0) =ᶠ[𝓝 s] fun r => power g f r t := by
      filter_upwards [v.openD.mem_nhds hs] with r hr
      exact (speed_constant v h hr t).symm
    exact ((power_derivative v h hs t).congr_of_eventuallyEq he).deriv.symm
  let F := fun r => pair g f S T (s,r) - r * k
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have hu := (momentum_derivative v h hs t).sub ((hasDerivAt_id' t).mul_const k)
    rwa [hk,one_mul,sub_self] at hu
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) 1 0
  simp only [F,one_mul,zero_mul,sub_zero] at he
  rw [show pair g f S T (s,1) - pair g f S T (s,0) = k by linarith only [he],← hk 0]
  exact power_derivative v h hs 0

/-- Vanishing endpoint acceleration and the mixed covariant derivative
give the endpoint term in the second variation. -/
lemma endpoint_derivative (hs : s ∈ D)
    (he : IsMetricGeodesicOn g (fun r => f (r,1)) D) :
    HasDerivAt (fun r => pair g f S T (r,1))
      (g (f (s,1)) (second g f (s,1)) (first f S (s,1))) s := by
  let a := f (s,1)
  let x := coord (E := E) f a
  let Γ := symbols g a
  let c := fun r => f (r,1)
  have ha := mem_chart_source E a
  have hx : ContDiffAt ℝ ∞ x (s,1) := (v.smooth s hs 1).2 _ ha
  have hc : ContinuousAt (fun r => (r,(1:ℝ))) s := continuousAt_id.prodMk continuousAt_const
  have hn := hc.eventually (v.nearby hs ha)
  have hs' : ∀ᶠ r in 𝓝 s, ∀ y z, metricInChart g a (x (r,1)) y z =
      metricInChart g a (x (r,1)) z y := by
    filter_upwards [hn] with r hr
    exact h.symm_in hr.2
  have hJ : HasDerivAt (fun r => ds x (r,1))
      (0 - Γ (x (s,1)) (ds x (s,1)) (ds x (s,1))) s := by
    have hu : deriv (chartAt E a ∘ c) =ᶠ[𝓝 s] fun r => ds x (r,1) := by
      filter_upwards [hn] with r hr
      exact (along_s (((v.smooth r hr.1 1).2 _ hr.2).differentiableAt (by simp))).deriv
    have hg := he.2 s hs a ha
    change HasDerivAt (deriv (chartAt E a ∘ c))
      (-(Γ (x (s,1)) (deriv (chartAt E a ∘ c) s) (deriv (chartAt E a ∘ c) s))) s at hg
    rw [hu.eq_of_nhds] at hg
    rw [zero_sub]
    exact hg.congr_of_eventuallyEq hu.symm
  have hU : HasDerivAt (fun r => dt x (r,1))
      (cross Γ x (s,1) - Γ (x (s,1)) (ds x (s,1)) (dt x (s,1))) s := by
    rw [cross,add_sub_cancel_right]
    exact along_s ((smooth_partial hx T).differentiableAt (by simp))
  have hd := hasDerivAt_metricPair (G := metricInChart g a) (Γ := Γ)
    (x := fun r => x (r,1)) (V := fun r => dt x (r,1)) (W := fun r => ds x (r,1))
    (a := cross Γ x (s,1)) (b := 0) hs' ((h.smooth _ _ ha).differentiableAt (by simp))
    (h.symbol_at ha) (along_s (hx.differentiableAt (by simp))) hU hJ
  rw [map_zero,add_zero] at hd
  rw [← cross_pair v h hs ha S]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hn] with r hr
  exact (show pair g f S T (r,1) = pair g f T S (r,1) from h.symm _ _ _).trans
    (pair_in (v.smooth _ hr.1 1) hr.2 g T S)

omit h [FiniteDimensional ℝ E] in
lemma initial_zero (hs : s ∈ D) {b : M} (hb : ∀ r ∈ D, f (r,0) = b) :
    first f S (s,0) = (0:E) := by
  let a := f (s,0)
  have hx := (v.smooth s hs 0).2 a (mem_chart_source E a)
  have he : (fun r => chartAt E a (f (r,0))) =ᶠ[𝓝 s] fun _ => chartAt E a b := by
    filter_upwards [v.openD.mem_nhds hs] with r hr
    rw [hb _ hr]
  exact (along_s (hx.differentiableAt (by simp))).unique
    ((hasDerivAt_const s (chartAt E a b)).congr_of_eventuallyEq he)

theorem variation_bounds (hs : s ∈ D) {b : M} (hb : ∀ r ∈ D, f (r,0) = b)
    (he : IsMetricGeodesicOn g (fun r => f (r,1)) D) :
    let J := first (E := E) f S (s,1)
    let W := second g f
    let k := g (f (s,1)) (W (s,1)) J
    HasDerivAt (deriv (fun r => power g f r 0)) k s ∧
    g b (W (s,0)) (W (s,0)) ≤ g (f (s,1)) J J ∧
    g (f (s,1)) J J ≤ k := by
  intro J W k
  have hj := v.jacobi h hs
  have hbds := jacobi_bounds h (T := 1) zero_lt_one
    (fun t _ => hj t (mem_univ t)) (initial_zero v hs hb)
  simp only [one_pow,one_mul,hb s hs] at hbds
  refine ⟨?_,hbds.1,hbds.2.1⟩
  apply (endpoint_derivative v h hs he).congr_of_eventuallyEq
  filter_upwards [v.openD.mem_nhds hs] with r hr
  rw [(first_variation v h hr).deriv]
  have hv : pair g f S T (r,0) = 0 := by
    rw [pair,initial_zero v hr hb,map_zero]
    rfl
  rw [hv,sub_zero]

end Hadamard
end ComplexFiberBundle.Analysis.HarmonicMaps
end
