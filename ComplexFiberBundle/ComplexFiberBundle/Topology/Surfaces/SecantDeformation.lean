import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ComplexFiberBundle.Topology.Surfaces.ChartSecantBounds

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Local one-parameter deformation through embeddings, with constant
center. No differentiability of the embeddings is needed. -/
structure LocalDeformation (x y : ℂ) where
  H : ℂ → I → ℂ
  U : Set ℂ
  nbd : U ∈ 𝓝 x
  center : ∀ t, H x t = y
  cont : ContinuousOn (Function.uncurry H) (U ×ˢ univ)
  inj : ∀ t, InjOn (fun z => H z t) U

namespace LocalDeformation

variable {x y : ℂ} (D : LocalDeformation x y)

lemma tube {V : Set ℂ} (hv : V ∈ 𝓝 y) :
    ∃ W ∈ 𝓝 x, W ⊆ D.U ∧ ∀ z ∈ W, ∀ t, D.H z t ∈ V := by
  let T := D.U ×ˢ (univ : Set I)
  let G := Function.uncurry D.H
  let A := T ∩ G ⁻¹' V
  have hs : ({x} : Set ℂ) ×ˢ (univ : Set I) ⊆ interior A := by
    rintro ⟨z,t⟩ ⟨(he : z = x),_⟩
    subst z
    have hT : T ∈ 𝓝 (x,t) := prod_mem_nhds D.nbd univ_mem
    have hG : ContinuousAt G (x,t) := D.cont.continuousAt hT
    have ht : G (x,t) = y := D.center t
    exact mem_interior_iff_mem_nhds.mpr (inter_mem hT (hG (ht ▸ hv)))
  obtain ⟨W,B,hW,_,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  have ht (z : ℂ) (hz : z ∈ W) (t : I) : (z,t) ∈ A :=
    interior_subset (h₃ (show (z,t) ∈ W ×ˢ B from ⟨hz,h₂ (mem_univ t)⟩))
  exact ⟨W,hW.mem_nhds (h₁ rfl),fun z hz => (ht z hz 0).1.1,fun z hz t => (ht z hz t).2⟩

theorem stable (L : SecantLaw) {V : Set ℂ} (hv : V ∈ 𝓝 y)
    {g : ℂ → ℂ} (hc : ContinuousOn g V) (hi : InjOn g V) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      L.angle (secants (fun z => g (D.H z 0)) x r) =
        L.angle (secants (fun z => g (D.H z 1)) x r) := by
  obtain ⟨W,hw,hs,hm⟩ := D.tube hv
  obtain ⟨R,hR,ht⟩ := Metric.mem_nhds_iff.mp hw
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hr'
  have hp : 0 < r := hr
  have hn (t : I) : nearEnd x r t ∈ W := ht (mem_ball.mpr (by rw [near_dist _ hp];exact hr'))
  have hf (t : I) : farEnd x r t ∈ W := ht (mem_ball.mpr (by rw [far_dist _ hp];exact hr'))
  have F : ContinuousOn (g ∘ Function.uncurry D.H) (W ×ˢ univ) :=
    hc.comp (D.cont.mono (prod_mono hs Subset.rfl)) (fun p h => hm p.1 h.1 p.2)
  have a : Continuous (nearEnd x r) := continuous_const.add
    (continuous_const.mul halfVector_continuous)
  have b : Continuous (farEnd x r) := continuous_const.sub
    (continuous_const.mul halfVector_continuous)
  let d : I → I → ℂ := fun u => secants (fun z => g (D.H z u)) x r
  have hd : Continuous (Function.uncurry d) :=
    (F.comp_continuous ((a.comp continuous_snd).prodMk continuous_fst)
      (fun p => ⟨hn p.2,mem_univ _⟩)).sub
    (F.comp_continuous ((b.comp continuous_snd).prodMk continuous_fst)
      (fun p => ⟨hf p.2,mem_univ _⟩))
  have hz (u t : I) : d u t ≠ 0 :=
    sub_ne_zero.mpr (fun e => near_far _ hp t
      (D.inj u (hs (hn t)) (hs (hf t)) (hi (hm _ (hn t) u) (hm _ (hf t) u) e)))
  exact L.family d hd hz (fun _ => secants_ends _ _ _) 0 1

end LocalDeformation

/-- A deformation through local embeddings joining two coordinate maps. -/
def Adjust (x y : ℂ) (f g : ℂ → ℂ) : Prop :=
  ∃ D : LocalDeformation x y, (fun z => D.H z 0) = f ∧ (fun z => D.H z 1) = g

namespace Adjust
variable {x y : ℂ} {f g : ℂ → ℂ}

theorem angle (h : Adjust x y f g) (L : SecantLaw)
    {V : Set ℂ} (hv : V ∈ 𝓝 y) {k : ℂ → ℂ} (hc : ContinuousOn k V) (hi : InjOn k V) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      L.angle (secants (k ∘ f) x r) = L.angle (secants (k ∘ g) x r) := by
  obtain ⟨D,rfl,rfl⟩ := h
  exact D.stable L hv hc hi

lemma pre (h : Adjust x y f g) {z : ℂ} {k : ℂ → ℂ} {U : Set ℂ}
    (hu : U ∈ 𝓝 z) (hc : ContinuousOn k U) (hi : InjOn k U) (he : k z = x) :
    Adjust z y (f ∘ k) (g ∘ k) := by
  obtain ⟨D,rfl,rfl⟩ := h
  let V := U ∩ k ⁻¹' D.U
  have hv : V ∈ 𝓝 z := inter_mem hu (hc.continuousAt hu (he ▸ D.nbd))
  have h₁ : ContinuousOn (fun p : ℂ × I => (k p.1,p.2)) (V ×ˢ univ) := by
    exact (hc.comp continuous_fst.continuousOn (show MapsTo Prod.fst (V ×ˢ (univ : Set I)) U from fun _ hp => hp.1.1)).prodMk
      continuous_snd.continuousOn
  have h₂ : MapsTo (fun p : ℂ × I => (k p.1,p.2)) (V ×ˢ univ) (D.U ×ˢ univ) :=
    fun _ hp => ⟨hp.1.2,hp.2⟩
  let J : LocalDeformation z y :=
    { H := fun p => D.H (k p)
      U := V
      nbd := hv
      center := fun t => by rw [he,D.center]
      cont := D.cont.comp h₁ h₂
      inj := fun t => (D.inj t).comp (hi.mono inter_subset_left) (fun _ hp => hp.2) }
  exact ⟨J,rfl,rfl⟩

lemma post (h : Adjust x y f g) {k : ℂ → ℂ} (hc : Continuous k) (hi : Function.Injective k) :
    Adjust x (k y) (k ∘ f) (k ∘ g) := by
  obtain ⟨D,rfl,rfl⟩ := h
  let J : LocalDeformation x (k y) :=
    { H := fun p s => k (D.H p s)
      U := D.U
      nbd := D.nbd
      center := fun t => congrArg k (D.center t)
      cont := hc.comp_continuousOn D.cont
      inj := fun t _ hu _ hv eq => D.inj t hu hv (hi eq) }
  exact ⟨J,rfl,rfl⟩

end Adjust

def tangentAffine (x y d z : ℂ) := y + d * (z - x)

lemma tangent_cont (x y d : ℂ) : Continuous (tangentAffine x y d) := by
  unfold tangentAffine
  fun_prop

lemma tangent_inj (x y : ℂ) {d : ℂ} (hd : d ≠ 0) :
    Function.Injective (tangentAffine x y d) := by
  intro s t he
  exact sub_left_inj.mp (mul_left_cancel₀ hd (add_left_cancel he))

lemma adjust_rotations (x y : ℂ) {d : ℂ} (hd : d ≠ 0) :
    Adjust x y (tangentAffine x y 1) (tangentAffine x y d) := by
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hp := isPathConnected_compl_singleton_of_one_lt_rank hr (0:ℂ)
  obtain ⟨p,hp⟩ := hp.joinedIn (1:ℂ) (show (1:ℂ) ∈ ({0}ᶜ : Set ℂ) from one_ne_zero)
    d (show d ∈ ({0}ᶜ : Set ℂ) from hd)
  let J : LocalDeformation x y :=
    { H := fun z t => tangentAffine x y (p t) z
      U := univ
      nbd := univ_mem
      center := fun t => by simp [tangentAffine]
      cont := (continuous_const.add ((p.continuous.comp continuous_snd).mul
        (continuous_fst.sub continuous_const))).continuousOn
      inj := fun t => (tangent_inj x y (show p t ≠ 0 from hp t)).injOn }
  refine ⟨J,?_,?_⟩
  · funext z
    exact congrArg (fun w => tangentAffine x y w z) p.source
  · funext z
    exact congrArg (fun w => tangentAffine x y w z) p.target

lemma interpolation_inj {a b : ℂ} (h : ‖b - a‖ < ‖a‖) (s : I) :
    a + (s.val : ℂ) * (b - a) ≠ 0 := by
  have hs : ‖(s.val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.property.1]
    exact s.property.2
  have hm : ‖(s.val : ℂ) * (b-a)‖ < ‖a‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt h
  intro he
  have hv : (s.val : ℂ) * (b-a) = -a := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
  rw [hv,norm_neg] at hm
  exact lt_irrefl _ hm

lemma adjust_derivative {g : ℂ → ℂ} {x d : ℂ} (h : HasStrictDerivAt g d x) (hd : d ≠ 0)
    (hg : Continuous g) : Adjust x (g x) (tangentAffine x (g x) d) g := by
  obtain ⟨U,hu,hs⟩ := strict_secants h hd
  let A := tangentAffine x (g x) d
  let H := fun (z : ℂ) (t : I) => A z + (t.val : ℂ) * (g z - A z)
  have hc : Continuous A := tangent_cont _ _ _
  have hf : Continuous (Function.uncurry H) :=
    (hc.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        ((hg.comp continuous_fst).sub (hc.comp continuous_fst)))
  have hi (t : I) : InjOn (fun z => H z t) U := by
    intro u hu v hv he
    by_contra hn
    apply interpolation_inj (hs u hu v hv hn) t
    have e : H u t - H v t = 0 := sub_eq_zero.mpr he
    unfold H A tangentAffine at e
    linear_combination e
  let J : LocalDeformation x (g x) :=
    { H := H
      U := U
      nbd := hu
      center := fun t => by simp [H,A,tangentAffine]
      cont := hf.continuousOn
      inj := hi }
  refine ⟨J,?_,?_⟩
  · funext z
    change H z 0 = A z
    simp [H]
  · funext z
    change H z 1 = g z
    simp [H]

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
