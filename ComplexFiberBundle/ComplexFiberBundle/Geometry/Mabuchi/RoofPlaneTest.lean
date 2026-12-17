import Mathlib

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace PlaneTest

/-- The real second derivative at the origin, keeping a first derivative
on a neighborhood so that sums can be differentiated directly. -/
def Second (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ HasDerivAt g a 0

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem Second.add (hf : Second f a) (hg : Second g b) :
    Second (fun t => f t + g t) (a+b) := by
  obtain ⟨f',h₁,h₂⟩ := hf
  obtain ⟨g',h₃,h₄⟩ := hg
  exact ⟨fun t => f' t + g' t,(h₁.and h₃).mono fun _ h => h.1.add h.2,h₂.add h₄⟩

theorem Second.nonpos (hf : Second f a) (hm : IsLocalMax f 0) : a ≤ 0 := by
  obtain ⟨d,h₁,h₂⟩ := hf
  have he : deriv f =ᶠ[𝓝 0] d := h₁.mono fun _ h => h.deriv
  have hd : deriv (deriv f) 0 = a := he.deriv_eq.trans h₂.deriv
  by_contra! h
  have hp := isLocalMin_of_deriv_deriv_pos (hd.symm ▸ h : 0 < deriv (deriv f) 0)
    hm.deriv_eq_zero h₁.self_of_nhds.continuousAt
  have hc : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, f t ≤ f 0 from hm,
      show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hp] with t ht ht' using le_antisymm ht ht'
  rw [← hd,hc.deriv.deriv_eq] at h
  simp at h

theorem second_square (x c : ℝ) : Second (fun t => c*(x+t)^2) (2*c) := by
  refine ⟨fun t => c*(2*(x+t)),Eventually.of_forall fun t => ?_,?_⟩
  · simpa using ((((hasDerivAt_id' t).const_add x).pow 2).const_mul c)
  · simpa [mul_comm] using (((hasDerivAt_id' (0:ℝ)).const_add x).const_mul 2).const_mul c

theorem second_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ w x) (v : E) :
    Second (fun t : ℝ => w (x+t • v)) (fderiv ℝ (fderiv ℝ w) x v v) := by
  let p := fun t : ℝ => x+t • v
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : p 0 = x := by simp [p]
  have hn : ContDiffAt ℝ ∞ w (p 0) := h0.symm ▸ h
  refine ⟨fun t => fderiv ℝ w (p t) v,?_,?_⟩
  · filter_upwards [(hp 0).continuousAt.eventually ((hn.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))] with t ht
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hp t)
  · have hd : ContDiffAt ℝ ∞ (fderiv ℝ w) (p 0) := hn.fderiv_right (by simp)
    have h' := ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (hp 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa only [h0,map_zero,add_zero] using! h'

/-- A strict lower bound for the planar Laplacian at one point. -/
def Above (F : ℝ → ℝ → ℝ) (s t c : ℝ) : Prop :=
  ∃ a b, Second (fun z => F (s+z) t) a ∧ Second (fun z => F s (t+z)) b ∧ c < a+b

variable {F G : ℝ → ℝ → ℝ} {s t c d : ℝ}

theorem Above.add (hF : Above F s t c) (hG : Above G s t d) :
    Above (fun x y => F x y + G x y) s t (c+d) := by
  obtain ⟨a,b,ha,hb,h⟩ := hF
  obtain ⟨a',b',ha',hb',h'⟩ := hG
  exact ⟨_,_,ha.add ha',hb.add hb',by linarith⟩

theorem Above.tilt (hF : Above F s t c) (A B : ℝ) :
    Above (fun x y => F x y + A*x^2 + B*y^2) s t (c+2*A+2*B) := by
  have hc (v : ℝ) : Second (fun _ => v) 0 :=
    ⟨fun _ => 0,Eventually.of_forall (hasDerivAt_const · v),hasDerivAt_const _ _⟩
  obtain ⟨a,b,ha,hb,h⟩ := hF
  exact ⟨_,_,(ha.add (second_square s A)).add (hc _),
    (hb.add (hc _)).add (second_square t B),by linarith⟩

def box := Icc (-1:ℝ) 1 ×ˢ Icc (-2:ℝ) 2

/-- The rectangle maximum principle, with only the two pure
directional second derivatives required at interior points. -/
theorem maximum (hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) box)
    (hs : ∀ s t, |s| < 1 → |t| < 2 → ∃ c, 0 ≤ c ∧ Above F s t c)
    (M : ℝ) (hb : ∀ s t, |s| ≤ 1 → |t| ≤ 2 → (|s| = 1 ∨ |t| = 2) → F s t ≤ M) :
    F 0 0 ≤ M := by
  have h0 : ((0,0) : ℝ × ℝ) ∈ box := by norm_num [box]
  obtain ⟨⟨s,t⟩,⟨hs',ht'⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,h0⟩ hc
  have h₁ : |s| ≤ 1 := abs_le.mpr hs'
  have h₂ : |t| ≤ 2 := abs_le.mpr ht'
  refine le_trans (hm h0) ?_
  change F s t ≤ M
  rcases h₁.eq_or_lt with h|u
  · exact hb s t h₁ h₂ (.inl h)
  rcases h₂.eq_or_lt with h|v
  · exact hb s t h₁ h₂ (.inr h)
  obtain ⟨c,hc',a,b,ha,hb',hgt⟩ := hs s t u v
  have hmax : IsLocalMax (fun p : ℝ × ℝ => F p.1 p.2) (s,t) :=
    hm.isLocalMax (prod_mem_nhds (Icc_mem_nhds (abs_lt.mp u).1 (abs_lt.mp u).2)
      (Icc_mem_nhds (abs_lt.mp v).1 (abs_lt.mp v).2))
  have hA : IsLocalMax (fun z => F (s+z) t) 0 := by
    have hp : Tendsto (fun z : ℝ => (s+z,t)) (𝓝 0) (𝓝 (s,t)) := by
      simpa using (show Continuous (fun z : ℝ => (s+z,t)) by fun_prop).tendsto 0
    change ∀ᶠ z in 𝓝 (0:ℝ), F (s+z) t ≤ F (s+0) t
    rw [add_zero]
    exact hp.eventually hmax
  have hB : IsLocalMax (fun z => F s (t+z)) 0 := by
    have hp : Tendsto (fun z : ℝ => (s,t+z)) (𝓝 0) (𝓝 (s,t)) := by
      simpa using (show Continuous (fun z : ℝ => (s,t+z)) by fun_prop).tendsto 0
    change ∀ᶠ z in 𝓝 (0:ℝ), F s (t+z) ≤ F s (t+0)
    rw [add_zero]
    exact hp.eventually hmax
  linarith only [ha.nonpos hA,hb'.nonpos hB,hgt,hc']

end PlaneTest
end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
