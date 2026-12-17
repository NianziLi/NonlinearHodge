import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv:2602.13838v3, §3.2, proof of Lemma 3.15.
The homogeneous equation for the antiholomorphic variation needs a local
bound on the spatial derivative of the field. We obtain that bound from
the smooth solution family by differentiating the identity ∂t Z = F ∘ Z
on a parameter neighborhood. Time derivatives are taken within the
closed interval.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.ParallelTransport.LiftLinearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fixedFirst {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (b : B) (u : E) :
    HasFDerivAt (fun v : E => (b,v)) (ContinuousLinearMap.inr ℝ B E) u := by
  have h : HasFDerivAt
      (fun v : E => (b,(0 : E)) + ContinuousLinearMap.inr ℝ B E v)
      (ContinuousLinearMap.inr ℝ B E) u :=
    (ContinuousLinearMap.inr ℝ B E).hasFDerivAt.const_add (b,(0 : E))
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun v => by
    change (b,v) = (b + 0,(0 : E) + v)
    rw [add_zero,zero_add]

private theorem fixedSecond (t : ℝ) (z : E) :
    HasFDerivAt (fun r : ℝ => (r,z)) (ContinuousLinearMap.inl ℝ ℝ E) t := by
  have h : HasFDerivAt
      (fun r : ℝ => ((0 : ℝ),z) + ContinuousLinearMap.inl ℝ ℝ E r)
      (ContinuousLinearMap.inl ℝ ℝ E) t :=
    (ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt.const_add ((0 : ℝ),z)
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun r => by
    change (r,z) = ((0 : ℝ) + r,z + 0)
    rw [zero_add,add_zero]

theorem derivativeOnSlice {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : Set ℝ} {V : Set E} {g : ℝ × E → H} {t : ℝ} {u : E}
    {L : (ℝ × E) →L[ℝ] H}
    (hd : HasFDerivWithinAt g L (J ×ˢ V) (t,u))
    (ht : t ∈ J) (hu : V ∈ 𝓝 u) :
    HasFDerivAt (fun v => g (t,v)) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) u := by
  have hm : MapsTo (fun v : E => (t,v)) V (J ×ˢ V) := fun _ hv => ⟨ht,hv⟩
  exact (hd.comp u (fixedFirst t u).hasFDerivWithinAt hm).hasFDerivAt hu

private theorem derivativeInTime {J : Set ℝ} {V : Set E} {g : ℝ × E → E}
    {t : ℝ} {z : E} {L : (ℝ × E) →L[ℝ] E}
    (hd : HasFDerivWithinAt g L (J ×ˢ V) (t,z)) (hz : z ∈ V) :
    HasDerivWithinAt (fun r => g (r,z)) (L (1,0)) J t := by
  have hm : MapsTo (fun r : ℝ => (r,z)) J (J ×ˢ V) := fun _ hr => ⟨hr,hz⟩
  have hf : HasFDerivWithinAt (fun r : ℝ => (r,z))
      (ContinuousLinearMap.inl ℝ ℝ E) J t :=
    (fixedSecond t z).hasFDerivWithinAt
  have h : HasFDerivWithinAt (g ∘ (fun r : ℝ => (r,z)))
      (L.comp (ContinuousLinearMap.inl ℝ ℝ E)) J t :=
    HasFDerivWithinAt.comp t hd hf hm
  exact h.hasDerivWithinAt

private theorem normFromComposition (L B C : E →L[ℝ] E)
    (he : L.comp B = C)
    (hb : ‖B - ContinuousLinearMap.id ℝ E‖ < (1 : ℝ) / 2) :
    ‖L‖ ≤ 2 * ‖C‖ := by
  let R := B - ContinuousLinearMap.id ℝ E
  have h : L.comp B - L.comp R = L := by
    apply ContinuousLinearMap.ext
    intro v
    change L (B v) - L (B v - v) = L v
    rw [map_sub,sub_sub_cancel]
  have h₁ := norm_sub_le (L.comp B) (L.comp R)
  rw [h,he] at h₁
  have h₂ : ‖L.comp R‖ ≤ ‖L‖ * ((1 : ℝ) / 2) :=
    (L.opNorm_comp_le R).trans (mul_le_mul_of_nonneg_left hb.le (norm_nonneg _))
  linarith

/-- A smooth solution family starting with the identity controls the
spatial derivative of its field near the initial time. -/
theorem initialFlowBound {a b : ℝ} {V : Set E} {u : E} {Z F : ℝ → E → E}
    (hab : a < b) (hV : IsOpen V) (hu : u ∈ V)
    (hi : ∀ z ∈ V, Z a z = z)
    (hode : ∀ t ∈ Icc a b, ∀ z ∈ V,
      DifferentiableAt ℝ (F t) (Z t z) ∧
      HasDerivWithinAt (fun r => Z r z) (F t (Z t z)) (Icc a b) t)
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × E => Z p.1 p.2) (Icc a b ×ˢ V)) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[Icc a b] a, ‖fderiv ℝ (F t) (Z t u)‖ ≤ M := by
  let J := Icc a b
  let U := J ×ˢ V
  let g : ℝ × E → E := fun p => Z p.1 p.2
  let G := fderivWithin ℝ g U
  let H := fderivWithin ℝ G U
  have ha : a ∈ J := ⟨le_rfl,hab.le⟩
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hab
  have hU : UniqueDiffOn ℝ U := hJ.prod hV.uniqueDiffOn
  have hG : ContDiffOn ℝ 1 G U := hc.fderivWithin hU (by simp)
  have hH : ContinuousOn H U :=
    (hG.fderivWithin (m := 0) hU (by simp)).continuousOn
  have dg (t : ℝ) (ht : t ∈ J) (z : E) (hz : z ∈ V) :
      HasFDerivWithinAt g (G (t,z)) U (t,z) :=
    (hc.differentiableOn (by simp) (t,z) ⟨ht,hz⟩).hasFDerivWithinAt
  let ev := ContinuousLinearMap.apply ℝ E ((1 : ℝ),(0 : E))
  let inc := ContinuousLinearMap.inr ℝ ℝ E
  let B (t : ℝ) := (G (t,u)).comp inc
  let C (t : ℝ) := ev.comp ((H (t,u)).comp inc)
  have vel (t : ℝ) (ht : t ∈ J) (z : E) (hz : z ∈ V) :
      F t (Z t z) = ev (G (t,z)) := by
    have hd : HasDerivWithinAt (fun r => Z r z) (G (t,z) (1,0)) J t :=
      derivativeInTime (J := J) (V := V) (g := g) (dg t ht z hz) hz
    exact ((hode t ht z hz).2.derivWithin (hJ t ht)).symm.trans
      (hd.derivWithin (hJ t ht))
  have dZ (t : ℝ) (ht : t ∈ J) : HasFDerivAt (Z t) (B t) u :=
    derivativeOnSlice (dg t ht u hu) ht (hV.mem_nhds hu)
  have hBa : B a = ContinuousLinearMap.id ℝ E := by
    have hid : HasFDerivAt (Z a) (ContinuousLinearMap.id ℝ E) u := by
      apply (ContinuousLinearMap.id ℝ E).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hu] with z hz
      exact hi z hz
    exact (dZ a ha).unique hid
  have hcomp (t : ℝ) (ht : t ∈ J) :
      (fderiv ℝ (F t) (Z t u)).comp (B t) = C t := by
    have dd : HasFDerivWithinAt G (H (t,u)) U (t,u) :=
      (hG.differentiableOn one_ne_zero (t,u) ⟨ht,hu⟩).hasFDerivWithinAt
    have de : HasFDerivAt (fun z => ev (G (t,z))) (C t) u :=
      ev.hasFDerivAt.comp u (derivativeOnSlice dd ht (hV.mem_nhds hu))
    have he : F t ∘ Z t =ᶠ[𝓝 u] fun z => ev (G (t,z)) := by
      filter_upwards [hV.mem_nhds hu] with z hz
      exact vel t ht z hz
    exact ((hode t ht u hu).1.hasFDerivAt.comp u (dZ t ht)).unique
      (de.congr_of_eventuallyEq he)
  have hq : ContinuousOn (fun t : ℝ => (t,u)) J :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hm : MapsTo (fun t : ℝ => (t,u)) J U := fun _ ht => ⟨ht,hu⟩
  have ci : ContinuousOn (fun _ : ℝ => inc) J := continuousOn_const
  have ce : ContinuousOn (fun _ : ℝ => ev) J := continuousOn_const
  have cB : ContinuousOn B J := (hG.continuousOn.comp hq hm).clm_comp ci
  have cC : ContinuousOn C J := ce.clm_comp ((hH.comp hq hm).clm_comp ci)
  have small : ∀ᶠ t in 𝓝[J] a,
      ‖B t - ContinuousLinearMap.id ℝ E‖ < (1 : ℝ) / 2 := by
    have hb : Tendsto B (𝓝[J] a) (𝓝 (B a)) := cB a ha
    simpa only [dist_eq_norm,hBa] using
      Metric.tendsto_nhds.mp hb ((1 : ℝ) / 2) (by norm_num)
  have bounded : ∀ᶠ t in 𝓝[J] a, ‖C t‖ < ‖C a‖ + 1 := by
    have hn : Tendsto (fun t => ‖C t‖) (𝓝[J] a) (𝓝 ‖C a‖) := cC.norm a ha
    have he : ∀ᶠ r in 𝓝 ‖C a‖, r < ‖C a‖ + 1 := Iio_mem_nhds (by linarith)
    exact hn.eventually he
  refine ⟨2 * (‖C a‖ + 1),?_⟩
  filter_upwards [self_mem_nhdsWithin,small,bounded] with t ht hs hb
  exact (normFromComposition _ _ _ (hcomp t ht) hs).trans
    (mul_le_mul_of_nonneg_left hb.le (by norm_num))

/-- Grönwall uniqueness with local right bounds. The last zero exists
by compactness, and a right bound there extends the zero set. -/
theorem zeroAtEnd {a b : ℝ} {L : ℝ → E →L[ℝ] E} {w : ℝ → E}
    (hab : a ≤ b)
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (L r (w r)) (Icc a b) r)
    (h0 : w a = 0)
    (hL : ∀ s ∈ Ico a b, ∃ M : ℝ, ∀ᶠ r in 𝓝[Icc s b] s, ‖L r‖ ≤ M) :
    w b = 0 := by
  have hc : ContinuousOn w (Icc a b) := fun r hr => (hw r hr).continuousWithinAt
  let g : Icc a b → E := fun r => w r.val
  have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hc
  let D := g ⁻¹' {(0 : E)}
  have hD : IsCompact D := (isClosed_singleton.preimage cg).isCompact
  have hn : D.Nonempty := ⟨⟨a,le_rfl,hab⟩,h0⟩
  obtain ⟨x,hx,hm⟩ := hD.exists_isMaxOn hn
    (show ContinuousOn (fun r : Icc a b => r.val) D from continuous_subtype_val.continuousOn)
  have hx0 : w x.val = 0 := hx
  rcases x.property.2.eq_or_lt with he | hxb
  · rw [← he]
    exact hx0
  obtain ⟨M,hM⟩ := hL x.val ⟨x.property.1,hxb⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hM
  let y := min b (x.val + δ / 2)
  have hxy : x.val < y := lt_min hxb (by linarith)
  have hyb : y ≤ b := min_le_left _ _
  have hyd : y ≤ x.val + δ / 2 := min_le_right _ _
  have hsub : Icc x.val y ⊆ Icc a b := Icc_subset_Icc x.property.1 hyb
  have bd (r : ℝ) (hr : r ∈ Icc x.val y) : ‖L r‖ ≤ M := by
    have hmem : r ∈ Metric.ball x.val δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith [hr.2]
    exact hball ⟨hmem,hr.1,hr.2.trans hyb⟩
  have der (r : ℝ) (hr : r ∈ Ico x.val y) :
      HasDerivWithinAt w (L r (w r)) (Ici r) r :=
    ((hw r (hsub (Ico_subset_Icc_self hr))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)
  have est (r : ℝ) (hr : r ∈ Ico x.val y) :
      ‖L r (w r)‖ ≤ M * ‖w r‖ + 0 := by
    rw [add_zero]
    exact ((L r).le_opNorm (w r)).trans
      (mul_le_mul_of_nonneg_right (bd r (Ico_subset_Icc_self hr)) (norm_nonneg _))
  have hy := norm_le_gronwallBound_of_norm_deriv_right_le
    (f' := fun r => L r (w r)) (hc.mono hsub) der
    (show ‖w x.val‖ ≤ 0 by simp [hx0]) est y ⟨hxy.le,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hy
  have hyD : (⟨y,hsub ⟨hxy.le,le_rfl⟩⟩ : Icc a b) ∈ D :=
    norm_eq_zero.mp (le_antisymm hy (norm_nonneg _))
  have hle : y ≤ x.val := hm hyD
  exact (hxy.not_ge hle).elim

end ComplexFiberBundle.Geometry.ParallelTransport.LiftLinearity
end
