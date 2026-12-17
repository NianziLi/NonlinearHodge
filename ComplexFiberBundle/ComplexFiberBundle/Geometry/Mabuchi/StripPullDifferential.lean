import ComplexFiberBundle.Geometry.Mabuchi.StripBoundaryDerivative
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripPull

open private strip_deriv_unique from ComplexFiberBundle.Geometry.Mabuchi.StripBoundaryDerivative

section Chain

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem nearDiff {u : E → H} {x : E} (h : ContDiffAt ℝ ∞ u x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
  have h₁ : ContDiffAt ℝ 1 u x := h.of_le (by simp)
  exact (h₁.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

theorem smoothD {u : E → H} {x : E} (h : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fderiv ℝ u) x := h.fderiv_right (by simp)

/-- The outer function need only have a differential in a neighborhood,
with its differential differentiable at the chosen image point. -/
theorem second {u : E → H} {v : H → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ∀ᶠ y in 𝓝 (u x), DifferentiableAt ℝ v y)
    (hd : DifferentiableAt ℝ (fderiv ℝ v) (u x)) :
    DifferentiableAt ℝ (fderiv ℝ (v ∘ u)) x ∧ ∀ a b,
      fderiv ℝ (fderiv ℝ (v ∘ u)) x a b =
        fderiv ℝ v (u x) (fderiv ℝ (fderiv ℝ u) x a b) +
        fderiv ℝ (fderiv ℝ v) (u x) (fderiv ℝ u x a) (fderiv ℝ u x b) := by
  have he : fderiv ℝ (v ∘ u) =ᶠ[𝓝 x] fun y => (fderiv ℝ v (u y)).comp (fderiv ℝ u y) := by
    filter_upwards [nearDiff hu,hu.continuousAt.tendsto.eventually hv] with y hy hy'
    exact fderiv_comp y hy' hy
  have h := (hd.hasFDerivAt.comp x (hu.differentiableAt (by simp)).hasFDerivAt).clm_comp
    (((smoothD hu).differentiableAt (by simp)).hasFDerivAt)
  have h' := h.congr_of_eventuallyEq he
  refine ⟨h'.differentiableAt,fun a b => ?_⟩
  rw [h'.fderiv]
  rfl

theorem second_smooth {u : E → H} {v : H → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v (u x)) (a b : E) :
    fderiv ℝ (fderiv ℝ (v ∘ u)) x a b =
      fderiv ℝ v (u x) (fderiv ℝ (fderiv ℝ u) x a b) +
      fderiv ℝ (fderiv ℝ v) (u x) (fderiv ℝ u x a) (fderiv ℝ u x b) :=
  (second hu (nearDiff hv) ((smoothD hv).differentiableAt (by simp))).2 a b

end Chain

variable {n : ℕ} {g : Coord n → Coord n} {p : StripPoint n}
    {A B : Coord n → Bilinear n} {f : StripPoint n → ℝ}
    {F : ℕ → StripPoint n → ℝ} {D K : Set (Coord n)}

def lift (g : Coord n → Coord n) (p : StripPoint n) : StripPoint n := (p.1,g p.2)

theorem smooth_lift (hg : ContDiffAt ℝ ∞ g p.2) : ContDiffAt ℝ ∞ (lift g) p :=
  contDiffAt_fst.prodMk (hg.comp p contDiffAt_snd)

theorem stripD_lift (ht : p.1 ∈ Icc (0:ℝ) 1) (hg : ContDiffAt ℝ ∞ g p.2)
    (hf : HasFDerivWithinAt f (stripD f (lift g p))
      (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) (lift g p)) :
    stripD (f ∘ lift g) p = (stripD f (lift g p)).comp (fderiv ℝ (lift g) p) := by
  have hm : MapsTo (lift g) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n)))
      (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) := fun _ hp => ⟨hp.1,mem_univ _⟩
  exact (hf.comp p ((smooth_lift hg).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    hm).fderivWithin (strip_deriv_unique p ⟨ht,mem_univ _⟩)

theorem slice_smooth (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun z => f (p.1,z)) p.2 :=
  hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_first (hf : ContDiffAt ℝ ∞ f p) :
    fderiv ℝ (fun z => f (p.1,z)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (Coord n)) := by
  have h₀ : HasFDerivAt (fun w : Coord n => (p.1,w)) (ContinuousLinearMap.inr ℝ ℝ (Coord n)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp p.2 h₀).fderiv

theorem slice_second (hg : ContDiffAt ℝ ∞ g p.2)
    (hf : ContDiffAt ℝ ∞ f (lift g p)) (a b : Coord n) :
    sliceH (f ∘ lift g) p a b =
      fderiv ℝ f (lift g p) (0,fderiv ℝ (fderiv ℝ g) p.2 a b) +
      sliceH f (lift g p) (fderiv ℝ g p.2 a) (fderiv ℝ g p.2 b) := by
  have h := second_smooth hg (slice_smooth hf) a b
  erw [slice_first hf] at h
  exact h

/-- A local right inverse recovers the differentiability of the original
differential at a point of second differentiability in the new chart. -/
theorem recover (hg : ContDiffAt ℝ ∞ g p.2)
    (hi : ∃ k : Coord n → Coord n, ContDiffAt ℂ ∞ k (g p.2) ∧ k (g p.2) = p.2 ∧
      ∀ᶠ y in 𝓝 (g p.2), g (k y) = y)
    (hf : ∀ᶠ y in 𝓝 (lift g p), DifferentiableAt ℝ f y)
    (hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ lift g)) p) :
    DifferentiableAt ℝ (fderiv ℝ f) (lift g p) := by
  obtain ⟨k,hk,h₀,he⟩ := hi
  have hp : lift k (lift g p) = p := by simp [lift,h₀]
  have hs : ContDiffAt ℝ ∞ (lift k) (lift g p) := smooth_lift (hk.restrict_scalars ℝ)
  have hu : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ (f ∘ lift g) y := by
    filter_upwards [nearDiff (smooth_lift hg),
      (smooth_lift hg).continuousAt.tendsto.eventually hf] with y hy hy'
    exact hy'.comp y hy
  have ha : f =ᶠ[𝓝 (lift g p)] (f ∘ lift g) ∘ lift k := by
    filter_upwards [(continuousAt_snd (p := lift g p)).tendsto.eventually he] with y hy
    simp [lift,hy]
  have h := (second (v := f ∘ lift g) hs (by rw [hp]; exact hu) (by rw [hp]; exact hd)).1
  exact h.congr_of_eventuallyEq ha.fderiv

theorem space (h : LocalApproximation A f D F) (ht : p.1 ∈ Ioo (0:ℝ) 1)
    (hg : ContDiffAt ℝ ∞ g p.2) (hm : g p.2 ∈ D)
    (hi : ∃ k : Coord n → Coord n, ContDiffAt ℂ ∞ k (g p.2) ∧ k (g p.2) = p.2 ∧
      ∀ᶠ y in 𝓝 (g p.2), g (k y) = y)
    (hdf : ∀ q ∈ Icc (0:ℝ) 1 ×ˢ D,
      HasFDerivWithinAt f (stripD f q) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) q)
    (hD : IsOpen D) (hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ lift g)) p) (a b : Coord n) :
    Tendsto (fun j => sliceH (F j ∘ lift g) p a b) atTop (𝓝 (sliceH (f ∘ lift g) p a b)) := by
  have hx : lift g p ∈ Icc (0:ℝ) 1 ×ˢ D := ⟨Ioo_subset_Icc_self ht,hm⟩
  have hn : ∀ᶠ q in 𝓝 (lift g p), DifferentiableAt ℝ f q := by
    filter_upwards [(isOpen_Ioo.prod hD).eventually_mem
      (show lift g p ∈ Ioo (0:ℝ) 1 ×ˢ D from ⟨ht,hm⟩)] with q hq
    have hq' : Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n)) ∈ 𝓝 q :=
      prod_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2) univ_mem
    exact ((hdf q ⟨Ioo_subset_Icc_self hq.1,hq.2⟩).hasFDerivAt hq').differentiableAt
  have hr := recover hg hi hn hd
  have hc : ContDiffAt ℝ ∞ (fun z : Coord n => (p.1,z)) (g p.2) :=
    contDiffAt_const.prodMk contDiffAt_id
  have hs : ∀ᶠ y in 𝓝 (g p.2), DifferentiableAt ℝ (fun w => f (p.1,w)) y := by
    filter_upwards [nearDiff hc,hc.continuousAt.tendsto.eventually hn] with y hy hu
    exact hu.comp y hy
  have he := (second hg hs (second hc hn hr).1).2 a b
  rw [stripD_space (Ioo_subset_Icc_self ht) (hdf _ hx)] at he
  have h₁ := h.first.tendsto_at hx
  have h₂ := h.space (lift g p) ⟨ht,hm⟩ hr (fderiv ℝ g p.2 a) (fderiv ℝ g p.2 b)
  let P := ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),fderiv ℝ (fderiv ℝ g) p.2 a b)
  have H := ((P.continuous.tendsto _).comp h₁).add h₂
  apply Tendsto.congr' (Eventually.of_forall fun j => (slice_second hg (h.smooth j _ hx) a b).symm)
  rw [show sliceH (f ∘ lift g) p a b = _ from he]
  exact H

end StripPull
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
