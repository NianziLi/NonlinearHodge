import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerPotentialKernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

namespace ComplexFiberBundle.Geometry.Mabuchi.PotentialConnection

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, near Proposition 5.27.
   These are the differentiation and kernel calculations for velocity
   potentials in the Kähler-form description of the Mabuchi metric.
   The imported ddc contains a factor of one half, so the real operator
   for dᶜf = -df ∘ J has coefficients 2 * ddc f. -/

section PartialDerivatives

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma directionRegular {F : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ F x) (a : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ F y a) x :=
  (dSmooth h).clm_apply contDiffAt_const

private lemma evaluateSecond {F : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ F x) (a b : E) :
    fderiv ℝ (fun y => fderiv ℝ F y a) x b =
      fderiv ℝ (fderiv ℝ F) x b a := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
  have hd := (dSmooth h).differentiableAt (by simp)
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv b

private lemma timeDirection {F : ℝ × E → ℝ} {t : ℝ} {z : E}
    (h : ContDiffAt ℝ ∞ F (t,z)) :
    HasDerivAt (fun s => F (s,z)) (fderiv ℝ F (t,z) (1,0)) t := by
  have hi : HasFDerivAt (fun s : ℝ => s) (ContinuousLinearMap.id ℝ ℝ) t :=
    (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
  have hc : HasFDerivAt (fun _ : ℝ => z) (0 : ℝ →L[ℝ] E) t :=
    hasFDerivAt_const _ _
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp t
    (hi.prodMk hc)).hasDerivAt

private lemma spaceDirection {F : ℝ × E → ℝ} {t : ℝ} {z : E}
    (h : ContDiffAt ℝ ∞ F (t,z)) (a : E) :
    fderiv ℝ (fun y => F (t,y)) z a = fderiv ℝ F (t,z) (0,a) := by
  have hc : HasFDerivAt (fun _ : E => t) (0 : E →L[ℝ] ℝ) z :=
    hasFDerivAt_const _ _
  have hi : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) z :=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt
  exact DFunLike.congr_fun ((h.differentiableAt (by simp)).hasFDerivAt.comp z
    (hc.prodMk hi)).fderiv a

variable {T : Set ℝ} {U : Set E} {P : ℝ → E → ℝ} {t : ℝ} {z : E}

private lemma sliceRegular (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ (fun p : ℝ × E => P p.1 p.2) (T ×ˢ U))
    (ht : T ∈ 𝓝 t) (hz : z ∈ U) : ContDiffAt ℝ ∞ (P t) z := by
  have hp : ContDiffAt ℝ ∞ (fun y : E => (t,y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (hP.contDiffAt (prod_mem_nhds ht (hU.mem_nhds hz))).comp z hp

private lemma timeSectionRegular (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ (fun p : ℝ × E => P p.1 p.2) (T ×ˢ U))
    (ht : T ∈ 𝓝 t) (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (fun y => deriv (fun s => P s y) t) z := by
  have h := hP.contDiffAt (prod_mem_nhds ht (hU.mem_nhds hz))
  have hp : ContDiffAt ℝ ∞ (fun y : E => (t,y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  apply ((directionRegular h ((1 : ℝ),(0 : E))).comp z hp).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with y hy
  exact (timeDirection (hP.contDiffAt (prod_mem_nhds ht (hU.mem_nhds hy)))).deriv

private lemma spatialSectionRegular (hT : IsOpen T) (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ (fun p : ℝ × E => P p.1 p.2) (T ×ˢ U)) (a : E) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => fderiv ℝ (P p.1) p.2 a) (T ×ˢ U) := by
  rintro ⟨s,x⟩ hx
  have hn : T ×ˢ U ∈ 𝓝 (s,x) :=
    prod_mem_nhds (hT.mem_nhds hx.1) (hU.mem_nhds hx.2)
  apply ContDiffAt.contDiffWithinAt
  apply (directionRegular (hP.contDiffAt hn) ((0 : ℝ),a)).congr_of_eventuallyEq
  filter_upwards [hn] with p hp
  exact spaceDirection (hP.contDiffAt
    (prod_mem_nhds (hT.mem_nhds hp.1) (hU.mem_nhds hp.2))) a

private lemma mixedTimeSpace (hT : IsOpen T) (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ (fun p : ℝ × E => P p.1 p.2) (T ×ˢ U))
    (ht : t ∈ T) (hz : z ∈ U) (a : E) :
    HasDerivAt (fun s => fderiv ℝ (P s) z a)
      (fderiv ℝ (fun y => deriv (fun s => P s y) t) z a) t := by
  let F : ℝ × E → ℝ := fun p => P p.1 p.2
  let e : ℝ × E := (1,0)
  let d : ℝ × E := (0,a)
  have h : ContDiffAt ℝ ∞ F (t,z) :=
    hP.contDiffAt (prod_mem_nhds (hT.mem_nhds ht) (hU.mem_nhds hz))
  have et : (fun y => deriv (fun s => P s y) t) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ F (t,y) e) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (timeDirection (F := F) (t := t) (z := y)
      (hP.contDiffAt (prod_mem_nhds (hT.mem_nhds ht) (hU.mem_nhds hy)))).deriv
  have es : (fun s => fderiv ℝ (P s) z a) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ F (s,z) d) := by
    filter_upwards [hT.mem_nhds ht] with s hs
    exact spaceDirection (F := F) (t := s) (z := z)
      (hP.contDiffAt (prod_mem_nhds (hT.mem_nhds hs) (hU.mem_nhds hz))) a
  have eq : fderiv ℝ (fun y => fderiv ℝ F (t,y) e) z a =
      fderiv ℝ (fun p => fderiv ℝ F p d) (t,z) e := by
    refine (spaceDirection (directionRegular h e) a).trans ?_
    change fderiv ℝ (fun p => fderiv ℝ F p e) (t,z) d = _
    rw [evaluateSecond h e d,evaluateSecond h d e]
    exact h.isSymmSndFDerivAt (by simp) d e
  rw [et.fderiv_eq,eq]
  exact (timeDirection (directionRegular h d)).congr_of_eventuallyEq es

/-- Schwarz's identity for the two scalar parameters of a family of forms. -/
theorem mixedTimes {S : Set ℝ} {R : ℝ → ℝ → ℝ} {s : ℝ}
    (hS : IsOpen S) (hT : IsOpen T)
    (hR : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => R p.1 p.2) (S ×ˢ T))
    (hs : s ∈ S) (ht : t ∈ T) :
    deriv (fun x => deriv (R x) t) s =
      deriv (fun y => deriv (fun x => R x y) s) t :=
  (mixedTimeSpace (P := R) hS hT hR hs ht (1 : ℝ)).deriv

private lemma hessianTime (hT : IsOpen T) (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ (fun p : ℝ × E => P p.1 p.2) (T ×ˢ U))
    (ht : t ∈ T) (hz : z ∈ U) (a b : E) :
    HasDerivAt (fun s => fderiv ℝ (fderiv ℝ (P s)) z a b)
      (fderiv ℝ (fderiv ℝ (fun y => deriv (fun s => P s y) t)) z a b) t := by
  have h := mixedTimeSpace (P := fun s y => fderiv ℝ (P s) y b) hT hU
    (spatialSectionRegular (P := P) hT hU hP b) ht hz a
  have he : (fun y => deriv (fun s => fderiv ℝ (P s) y b) t) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (fun x => deriv (fun s => P s x) t) y b) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (mixedTimeSpace (P := P) hT hU hP ht hy b).deriv
  have hq := timeSectionRegular (P := P) hU hP (hT.mem_nhds ht) hz
  rw [he.fderiv_eq,evaluateSecond hq b a] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hT.mem_nhds ht] with s hs
  exact (evaluateSecond (sliceRegular (P := P) hU hP (hT.mem_nhds hs) hz) b a).symm

end PartialDerivatives

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Joint smoothness of a time-dependent potential in every holomorphic patch. -/
def SmoothAlong (T : Set ℝ) (v : ℝ → Y → ℝ) : Prop :=
  ∀ c : Patch n Y, ContDiffOn ℝ ∞
    (fun p : ℝ × Coord n => v p.1 (c.param p.2)) (T ×ˢ c.dom)

def NormalAt (A : Forms n Y) (p : Y → ℝ) : Prop :=
  SmoothPotential (n := n) p ∧ (∫ y, p y ∂dV A) = 0

def SameTangent (p q : Y → ℝ) : Prop :=
  ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
    2 * ddc p c z a b = 2 * ddc q c z a b

def timePotential (v : ℝ → Y → ℝ) (t : ℝ) (y : Y) : ℝ :=
  deriv (fun s => v s y) t

lemma smoothFromPatches {p : Y → ℝ}
    (h : ∀ (c : Patch n Y) z, z ∈ c.dom → ContDiffAt ℝ ∞ (p ∘ c.param) z) :
    SmoothPotential (n := n) p := by
  refine ⟨?_,fun c z hz => (h c z hz).contDiffWithinAt⟩
  apply in_chart_continuous (n := n)
  intro c _ x hx
  have h0 : ContDiffAt ℝ ∞ (fun y : RealCoord n => ((0 : ℝ),y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have ha : ContDiffAt ℝ ∞ (fun y : RealCoord n => realAxes n y) x :=
    (timeAxesSmooth (n := n) ((0 : ℝ),x)).snd.comp x h0
  exact ((h c (realAxes n x) hx).comp x ha).continuousAt

lemma patchDiff {p : Y → ℝ} (hp : SmoothPotential (n := n) p)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    DifferentiableAt ℝ (p ∘ c.param) z :=
  ((hp.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)

variable {T : Set ℝ} {v : ℝ → Y → ℝ} {t : ℝ}

lemma smoothSlice (hv : SmoothAlong (n := n) T v) (ht : T ∈ 𝓝 t) :
    SmoothPotential (n := n) (v t) := by
  apply smoothFromPatches
  intro c z hz
  exact sliceRegular (P := fun s => v s ∘ c.param) c.openDom (hv c) ht hz

lemma smoothTime (hv : SmoothAlong (n := n) T v) (ht : T ∈ 𝓝 t) :
    SmoothPotential (n := n) (timePotential v t) := by
  apply smoothFromPatches
  intro c z hz
  exact timeSectionRegular (P := fun s => v s ∘ c.param) c.openDom (hv c) ht hz

lemma timeAt (hv : SmoothAlong (n := n) T v) (ht : T ∈ 𝓝 t) (y : Y) :
    HasDerivAt (fun s => v s y) (timePotential v t y) t := by
  obtain ⟨c,hy⟩ := patchCover (n := n) y
  obtain ⟨hz,he,_⟩ := readSpec c hy
  have h : DifferentiableAt ℝ (fun s => v s (c.param (reader c y))) t :=
    (timeDirection (F := fun p : ℝ × Coord n => v p.1 (c.param p.2))
      (t := t) (z := reader c y)
      ((hv c).contDiffAt (prod_mem_nhds ht (c.openDom.mem_nhds hz)))).differentiableAt
  rw [he] at h
  exact h.hasDerivAt

/-- Differentiation of the actual tangent form commutes with real ddᶜ. -/
theorem hasDerivAt_realDDC (hv : SmoothAlong (n := n) T v) (ht : T ∈ 𝓝 t)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    HasDerivAt (fun s => 2 * ddc (v s) c z a b)
      (2 * ddc (timePotential v t) c z a b) t := by
  have hi : t ∈ interior T := mem_interior_iff_mem_nhds.mpr ht
  have hP : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => v p.1 (c.param p.2))
      (interior T ×ˢ c.dom) :=
    (hv c).mono (fun _ h => ⟨interior_subset h.1,h.2⟩)
  have hd := hessianTime (P := fun s => v s ∘ c.param)
    isOpen_interior c.openDom hP hi hz
  exact (((hd b (Complex.I • a)).sub (hd a (Complex.I • b))).div_const
    (2 : ℝ)).const_mul 2

variable {p q : Y → ℝ} {ref A : Forms n Y}

lemma smoothSub (hp : SmoothPotential (n := n) p)
    (hq : SmoothPotential (n := n) q) : SmoothPotential (n := n) (p - q) :=
  ⟨hp.1.sub hq.1,fun c => (hp.2 c).sub (hq.2 c)⟩

lemma realDDC_sub (hp : SmoothPotential (n := n) p)
    (hq : SmoothPotential (n := n) q) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) (a b : Coord n) :
    2 * ddc (p - q) c z a b = 2 * ddc p c z a b - 2 * ddc q c z a b := by
  have he : fderiv ℝ ((p - q) ∘ c.param) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ (p ∘ c.param) x - fderiv ℝ (q ∘ c.param) x) := by
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact ((patchDiff hp c x hx).hasFDerivAt.sub
      (patchDiff hq c x hx).hasFDerivAt).fderiv
  have hf := (dSmooth ((hp.2 c).contDiffAt (c.openDom.mem_nhds hz))).differentiableAt
    (by simp)
  have hg := (dSmooth ((hq.2 c).contDiffAt (c.openDom.mem_nhds hz))).differentiableAt
    (by simp)
  have h2 : fderiv ℝ (fderiv ℝ ((p - q) ∘ c.param)) z =
      fderiv ℝ (fderiv ℝ (p ∘ c.param)) z - fderiv ℝ (fderiv ℝ (q ∘ c.param)) z :=
    he.fderiv_eq.trans (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  simp only [ddc,h2,ContinuousLinearMap.sub_apply]
  ring

private lemma differenceKernel (hp : SmoothPotential (n := n) p)
    (hq : SmoothPotential (n := n) q) (he : SameTangent (n := n) p q) :
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
      2 * ddc (p - q) c z a b = 0 := by
  intro c z hz a b
  rw [realDDC_sub hp hq c z hz a b,he c z hz a b,sub_self]

/-- The kernel is componentwise constant. Global centering selects a unique
    representative on a connected fiber. -/
theorem compareNormal (hA : H0 ref A) (hp : NormalAt A p) (hq : NormalAt A q)
    (he : SameTangent (n := n) p q) :
    (∀ x : Y, ∀ y ∈ connectedComponent x, p y - q y = p x - q x) ∧
    (ConnectedSpace Y → p = q) := by
  have hk := kahlerPotentialKernel ref A hA (p - q) (smoothSub hp.1 hq.1)
  have h0 := differenceKernel hp.1 hq.1 he
  refine ⟨hk.1.mp h0,?_⟩
  intro hc
  letI : ConnectedSpace Y := hc
  have hi : (∫ y, (p - q) y ∂dV A) = 0 := by
    change (∫ y, p y - q y ∂dV A) = 0
    rw [integral_sub (continuous_integrable hA.2.1 hp.1.1)
      (continuous_integrable hA.2.1 hq.1.1),hp.2,hq.2,sub_self]
  funext y
  apply sub_eq_zero.mp
  have hy := (hk.2 h0 y).2 y mem_connectedComponent
  have hu : connectedComponent y = Set.univ := by
    have hU : IsPreconnected (Set.univ : Set Y) :=
      (inferInstance : PreconnectedSpace Y).1
    exact Set.Subset.antisymm (Set.subset_univ _)
      (hU.subset_connectedComponent (Set.mem_univ y))
  rw [hu,Measure.restrict_univ,hi,zero_div] at hy
  exact hy

/-- The first differential is independent of the potential chosen to
    represent a tangent form, including on disconnected fibers. -/
theorem sameDifferential (hA : H0 ref A) (hp : SmoothPotential (n := n) p)
    (hq : SmoothPotential (n := n) q) (he : SameTangent (n := n) p q)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    fderiv ℝ (p ∘ c.param) z = fderiv ℝ (q ∘ c.param) z := by
  have hk := (kahlerPotentialKernel ref A hA (p - q) (smoothSub hp hq)).1.mp
    (differenceKernel hp hq he)
  obtain ⟨r,hr,hrd⟩ := Metric.mem_nhds_iff.mp (c.openDom.mem_nhds hz)
  have hcont : ContinuousOn c.param (Metric.ball z r) :=
    fun x hx => (c.hol x (hrd hx)).continuousAt.continuousWithinAt
  have hconn : IsPreconnected (c.param '' Metric.ball z r) :=
    (convex_ball z r).isPreconnected.image c.param hcont
  have hs : c.param '' Metric.ball z r ⊆ connectedComponent (c.param z) :=
    hconn.subset_connectedComponent ⟨z,Metric.mem_ball_self hr,rfl⟩
  have hlocal : (p ∘ c.param) =ᶠ[𝓝 z]
      (fun x => (p (c.param z) - q (c.param z)) + (q ∘ c.param) x) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    have h := hk (c.param z) (c.param x) (hs ⟨x,hx,rfl⟩)
    change p (c.param x) - q (c.param x) = p (c.param z) - q (c.param z) at h
    exact sub_eq_iff_eq_add.mp h
  rw [hlocal.fderiv_eq]
  exact ((patchDiff hq c z hz).hasFDerivAt.const_add _).fderiv

end ComplexFiberBundle.Geometry.Mabuchi.PotentialConnection
end
