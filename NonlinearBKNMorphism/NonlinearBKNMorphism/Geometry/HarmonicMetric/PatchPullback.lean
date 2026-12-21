import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKAntiTransition

/-!
# Pulling a local Kähler metric through a chart change

Transition germs and the chart transformations themselves are obtained
from the inverse fields of the patches. The second differential terms
in the exterior derivative cancel by symmetry and alternation.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace NonlinearBKNMorphism.Polarized.Jumping

set_option maxHeartbeats 800000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

namespace PatchPullback

variable {c d e : Patch n Y} {x y : Coord n} {g k : Coord n → Coord n}

structure Change (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n) : Prop where
  source : x ∈ c.dom
  target : g x ∈ d.dom
  diff : DifferentiableAt ℂ g x
  near : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)

theorem change_at (hx : x ∈ c.dom) (hy : y ∈ d.dom) (he : c.param x = d.param y) :
    ∃ g : Coord n → Coord n, g x = y ∧ Change c d x g := by
  obtain ⟨r,hr⟩ := d.inverse
  let g := r ∘ c.param
  have hg : g x = y := by rw [show g x = r (c.param x) from rfl,he,(hr y hy).1]
  refine ⟨g,hg,hx,hg.symm ▸ hy,mdifferentiableAt_iff_differentiableAt.mp
    ((hr y hy).2.comp_of_eq x (c.hol _ hx) he),?_⟩
  have hi : c.param x ∈ d.param '' d.dom := ⟨y,hy,he.symm⟩
  filter_upwards [(c.hol x hx).continuousAt.eventually (d.openImage.eventually_mem hi)]
    with z hz
  obtain ⟨w,hw,e⟩ := hz
  change c.param z = d.param (r (c.param z))
  rw [← e,(hr _ hw).1]

namespace Change

theorem eventually (h : Change c d x g) : ∀ᶠ z in 𝓝 x, Change c d z g := by
  filter_upwards [c.openDom.eventually_mem h.source,
    h.diff.continuousAt.eventually (d.openDom.eventually_mem h.target),
    antiTransition_hol c d x g h.source h.target h.diff h.near,h.near.eventually_nhds]
    with z hz ht hd he
  exact ⟨hz,ht,hd,he⟩

theorem comp (h : Change c d x g) (h' : Change d e (g x) k) :
    Change c e x (k ∘ g) := by
  refine ⟨h.source,h'.target,h'.diff.comp x h.diff,?_⟩
  filter_upwards [h.near,h.diff.continuousAt.eventually h'.near] with z hz he
  exact hz.trans he

theorem unique (h : Change c d x g) (h' : Change c d x k) : g =ᶠ[𝓝 x] k := by
  obtain ⟨r,hr⟩ := d.inverse
  filter_upwards [h.eventually,h'.eventually] with z hz hz'
  calc
    _ = r (d.param (g z)) := (hr _ hz.target).1.symm
    _ = r (d.param (k z)) := congrArg r (hz.near.self_of_nhds.symm.trans hz'.near.self_of_nhds)
    _ = k z := (hr _ hz'.target).1

theorem ident (hx : x ∈ c.dom) : Change c c x id :=
  ⟨hx,hx,differentiableAt_id,Eventually.of_forall fun _ => rfl⟩

theorem injective (h : Change c d x g) : Function.Injective (fderiv ℝ g x) := by
  obtain ⟨k,_,hk⟩ := change_at h.target h.source h.near.self_of_nhds.symm
  have he := ((h.comp hk).unique (ident h.source)).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hk.diff.restrictScalars ℝ) (h.diff.restrictScalars ℝ),fderiv_id] at he
  exact Function.LeftInverse.injective (show Function.LeftInverse (fderiv ℝ k (g x))
    (fderiv ℝ g x) from fun v => DFunLike.congr_fun he v)

theorem smooth (h : Change c d x g) : ContDiffAt ℝ ∞ g x :=
  contDiffAt_of_eventually_differentiableAt
    (antiTransition_hol c d x g h.source h.target h.diff h.near)

end Change

def pull (A : Coord n → Bilinear n) (g : Coord n → Coord n) (x : Coord n) : Bilinear n :=
  ((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip (fderiv ℝ g x)).comp
    ((A (g x)).comp (fderiv ℝ g x))

variable {A : Coord n → Bilinear n}

theorem pull_smooth (hg : ContDiffAt ℝ ∞ g x) (hA : ContDiffAt ℝ ∞ A (g x)) :
    ContDiffAt ℝ ∞ (pull A g) x := by
  have hd := hg.fderiv_right (m := ∞) (by simp)
  exact ((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip.contDiff.contDiffAt.comp
    x hd).clm_comp ((hA.comp x hg).clm_comp hd)

private theorem evaluation (ha : DifferentiableAt ℝ A x) (i j k : Coord n) :
    fderiv ℝ (fun z => A z j k) x i = fderiv ℝ A x i j k := by
  have d (v : Coord n) : DifferentiableAt ℝ (fun _ : Coord n => v) x :=
    differentiableAt_const _
  rw [fderiv_clm_apply (ha.clm_apply (d j)) (d k),fderiv_clm_apply ha (d j)]
  simp

private theorem pull_derivative (hg : ContDiffAt ℝ ∞ g x)
    (hA : ContDiffAt ℝ ∞ A (g x)) (i j k : Coord n) :
    fderiv ℝ (pull A g) x i j k =
      A (g x) (fderiv ℝ g x j) (fderiv ℝ (fderiv ℝ g) x i k) +
      (A (g x) (fderiv ℝ (fderiv ℝ g) x i j) (fderiv ℝ g x k) +
        fderiv ℝ A (g x) (fderiv ℝ g x i) (fderiv ℝ g x j) (fderiv ℝ g x k)) := by
  have d := (hA.differentiableAt (by simp)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt
  have dg := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have da (v : Coord n) := dg.clm_apply (hasFDerivAt_const v x)
  have hj := da j
  have hk := da k
  rw [ContinuousLinearMap.comp_zero,zero_add] at hj hk
  have e := ((d.clm_apply hj).clm_apply hk).fderiv
  rw [← evaluation ((pull_smooth hg hA).differentiableAt (by simp))]
  exact DFunLike.congr_fun e i

theorem pull_closed (hg : ContDiffAt ℝ ∞ g x) (hA : ContDiffAt ℝ ∞ A (g x))
    (hs : ∀ v, A (g x) v v = 0)
    (hc : ∀ i j k, fderiv ℝ A (g x) i j k + fderiv ℝ A (g x) j k i +
      fderiv ℝ A (g x) k i j = 0) (i j k : Coord n) :
    fderiv ℝ (pull A g) x i j k + fderiv ℝ (pull A g) x j k i +
      fderiv ℝ (pull A g) x k i j = 0 := by
  have hsk (v w : Coord n) : A (g x) v w = -A (g x) w v := by
    have e := hs (v+w)
    simp only [map_add,add_apply,hs,zero_add,add_zero] at e
    exact eq_neg_of_add_eq_zero_right e
  have h := hg.isSymmSndFDerivAt (by simp)
  rw [pull_derivative hg hA,pull_derivative hg hA,pull_derivative hg hA,
    h.eq k i,h.eq j i,h.eq k j,hsk (fderiv ℝ g x i),hsk (fderiv ℝ g x j),
    hsk (fderiv ℝ g x k)]
  linarith only [hc (fderiv ℝ g x i) (fderiv ℝ g x j) (fderiv ℝ g x k)]

end PatchPullback
end NonlinearBKNMorphism.Polarized.Jumping
