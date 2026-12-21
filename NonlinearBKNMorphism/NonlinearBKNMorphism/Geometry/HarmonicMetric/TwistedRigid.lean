import NonlinearBKNMorphism.Geometry.HarmonicMetric.EllipticFieldClass
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedAtlas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real holomorphy potentials on a twisted ruled surface

A nonzero holomorphic gradient has both its extrema on the distinguished
sections. Consequently a real potential that vanishes on both sections
is identically zero. This works for any Kähler metric on the surface.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

def axes (u : ℂ) : Set (Twisted u) := {y | ∃ i z, param u i ![z,0] = y}

theorem split_cover (u : ℂ) (y : Twisted u) : ∃ i z w, param u i ![z,w] = y := by
  obtain ⟨i,a,x,_,h⟩ := patch_surjective u y
  have he : ![x 0,x 1] = x := by funext k; fin_cases k <;> rfl
  exact ⟨i,x 0,x 1,by rw [he]; exact h⟩

variable {u : ℂ} {f : Twisted u → ℝ}

theorem continuous_of_patches
    (hf : ∀ c : Patch 2 (Twisted u), ContDiffOn ℝ ∞ (f ∘ c.param) c.dom) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨i,a,x,hx,rfl⟩ := patch_surjective u y
  let c := patch u i a
  let e := chart u i a
  have hy : c.param x ∈ e.source := e.map_target hx
  have he : e (c.param x) = x := e.right_inv hx
  have h : ContinuousAt (f ∘ c.param) (e (c.param x)) := by
    rw [he]
    exact (hf c).continuousOn.continuousAt (c.openDom.mem_nhds hx)
  apply (h.comp (e.continuousAt hy)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hy] with y hy'
  exact congrArg f (e.left_inv hy').symm

variable {om : Forms 2 (Twisted u)} {W : Patch 2 (Twisted u) → Coord 2 → Coord 2}

theorem zero_of_extr (ho : Kahler om)
    (hg : ∀ c : Patch 2 (Twisted u), ∀ x ∈ c.dom, ∀ v,
      om c x (W c x) (I • v) = fderiv ℝ (f ∘ c.param) x v)
    (i : Bool) (z w : ℂ) (h : IsLocalExtr f (param u i ![z,w])) :
    W (patch u i z) ![z,w] = 0 := by
  let c := patch u i z
  let x : Coord 2 := ![z,w]
  have hx := patch_mem u i z w
  have hr : IsLocalExtr (f ∘ c.param) x :=
    h.comp_continuous (param_continuous u i).continuousAt
  by_contra hn
  have hp := ((ho.1 c).2.2 x hx).2.2.1 _ hn
  rw [hg c x hx,hr.fderiv_eq_zero,zero_apply] at hp
  exact (lt_irrefl _) hp

theorem zero_of_field
    (hf : ∀ c : Patch 2 (Twisted u), ContDiffOn ℝ ∞ (f ∘ c.param) c.dom)
    (hz : ∀ y ∈ axes u, f y = 0)
    (hg : ∀ c : Patch 2 (Twisted u), ∀ x ∈ c.dom, ∀ v,
      om c x (W c x) (I • v) = fderiv ℝ (f ∘ c.param) x v)
    (hw : ∀ i z w, W (patch u i z) ![z,w] = 0) (y : Twisted u) : f y = 0 := by
  obtain ⟨i,z,w,rfl⟩ := split_cover u y
  have hf' : Differentiable ℝ (f ∘ param u i) := by
    intro x
    let c := patch u i (x 0)
    exact ((hf c).contDiffAt (c.openDom.mem_nhds (mem_target u i x))).differentiableAt (by simp)
  have he (x : Coord 2) : fderiv ℝ (f ∘ param u i) x = 0 := by
    let c := patch u i (x 0)
    have e : W c x = 0 := by
      have h := hw i (x 0) (x 1)
      rw [show ![x 0,x 1] = x by funext j; fin_cases j <;> rfl] at h
      exact h
    ext v
    change fderiv ℝ (f ∘ c.param) x v = 0
    rw [← hg c x (mem_target u i x),e,map_zero,zero_apply]
  exact (is_const_of_fderiv_eq_zero hf' he ![z,w] ![z,0]).trans
    (hz _ ⟨i,z,rfl⟩)

theorem rigid (hu : ‖u‖ = 1) (hn : u ≠ 1) (ho : Kahler om)
    (f : Twisted u → ℝ)
    (hf : ∀ c : Patch 2 (Twisted u), ContDiffOn ℝ ∞ (f ∘ c.param) c.dom)
    (hz : ∀ y ∈ axes u, f y = 0) (W : Patch 2 (Twisted u) → Coord 2 → Coord 2)
    (hl : Lattice.FieldLaw u (fun i z w => W (patch u i z) ![z,w]))
    (hg : ∀ c : Patch 2 (Twisted u), ∀ x ∈ c.dom, ∀ v,
      om c x (W c x) (I • v) = fderiv ℝ (f ∘ c.param) x v)
    (y : Twisted u) : f y = 0 := by
  obtain ⟨c,d,h₁,h₂⟩ := hl.classification hu hn
  have h (p : Twisted u) (he : IsLocalExtr f p) : f p = 0 := by
    obtain ⟨i,z,w,rfl⟩ := split_cover u p
    have h₀ := zero_of_extr ho hg i z w he
    by_cases wh : w = 0
    · exact hz _ ⟨i,z,by rw [wh]⟩
    have hc : c = 0 ∧ d = 0 := by
      cases i
      · rw [h₁] at h₀
        exact ⟨congrFun h₀ 0,(mul_eq_zero.mp
          (show d*w = 0 from congrFun h₀ 1)).resolve_right wh⟩
      · rw [h₂] at h₀
        exact ⟨congrFun h₀ 0,neg_eq_zero.mp ((mul_eq_zero.mp
          (show -d*w = 0 from congrFun h₀ 1)).resolve_right wh)⟩
    apply zero_of_field hf hz hg
    intro j a b
    cases j
    · rw [h₁,hc.1,hc.2,zero_mul]
      funext k
      fin_cases k <;> rfl
    · rw [h₂,hc.1,hc.2,neg_zero,zero_mul]
      funext k
      fin_cases k <;> rfl
  have hc := (continuous_of_patches hf).continuousOn (s := univ)
  obtain ⟨l,_,hl'⟩ := isCompact_univ.exists_isMinOn ⟨y,mem_univ _⟩ hc
  obtain ⟨r,_,hr'⟩ := isCompact_univ.exists_isMaxOn ⟨y,mem_univ _⟩ hc
  have hmin := h l (Or.inl (hl'.isLocalMin univ_mem))
  have hmax := h r (Or.inr (hr'.isLocalMax univ_mem))
  exact le_antisymm ((hr' (mem_univ y)).trans_eq hmax) (hmin.symm.trans_le (hl' (mem_univ y)))

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

