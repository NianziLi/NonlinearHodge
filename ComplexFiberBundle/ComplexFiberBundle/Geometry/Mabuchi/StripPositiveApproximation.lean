import ComplexFiberBundle.Geometry.Mabuchi.StripPositivePerturbation
import ComplexFiberBundle.Geometry.Mabuchi.StripSumUniform

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y}

open StripSum

namespace StripPerturbation

def δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)

theorem δ_tends : Tendsto δ atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : ℕ → ℕ} {x : E} {f q : E → G}

theorem mix_first (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ q x) (a : ℝ) :
    fderiv ℝ (fun p => (1-a) • f p + a • q p) x =
      (1-a) • fderiv ℝ f x + a • fderiv ℝ q x :=
  ((hf.hasFDerivAt.const_smul (1-a)).add (hq.hasFDerivAt.const_smul a)).fderiv

theorem mix_second (hf : ContDiffAt ℝ ∞ f x) (hq : ContDiffAt ℝ ∞ q x) (a : ℝ) :
    fderiv ℝ (fderiv ℝ (fun p => (1-a) • f p + a • q p)) x =
      (1-a) • fderiv ℝ (fderiv ℝ f) x + a • fderiv ℝ (fderiv ℝ q) x := by
  have he : fderiv ℝ (fun p => (1-a) • f p + a • q p) =ᶠ[𝓝 x]
      fun p => (1-a) • fderiv ℝ f p + a • fderiv ℝ q p := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      (hq.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with p hf' hq'
    exact mix_first (hf'.differentiableAt (by simp)) (hq'.differentiableAt (by simp)) a
  exact he.fderiv_eq.trans (mix_first
    ((hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
    ((hq.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) a)

theorem mix_norm (j : ℕ) (u v : G) : ‖(1-δ j) • u + δ j • v‖ ≤ ‖u‖+‖v‖ := by
  have h₀ : 0 ≤ δ j := by unfold δ; positivity
  have h₁ : δ j ≤ 1 := div_le_self zero_le_one (by simp)
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg h₀]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h₀))
    (mul_le_of_le_one_left (norm_nonneg _) h₁)

omit [NormedSpace ℝ E] in
theorem mix_uniform {K : Set E} {u v : ℕ → E → G}
    (hk : IsCompact K) (hφ : Tendsto φ atTop atTop)
    (hu : TendstoUniformlyOn u f atTop K) (hc : ∀ j, ContinuousOn (u j) K)
    (hq : ContinuousOn q K)
    (hv : ∀ j, ∀ p ∈ K, v j p = (1-δ j) • u (φ j) p + δ j • q p) :
    TendstoUniformlyOn v f atTop K := by
  apply Moves.uniform _ hk (hu.continuousOn (Eventually.of_forall hc).frequently)
  intro j hj x p hp hx ht
  have hs := uniform_moves hu hc (φ ∘ j) (hφ.comp hj) x p hp hx ht
  have hs' := (hq p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall hx⟩)
  have hδ := δ_tends.comp hj
  have hlim := ((tendsto_const_nhds (x:=(1:ℝ))).sub hδ).smul hs |>.add (hδ.smul hs')
  rw [sub_zero,one_smul,zero_smul,add_zero] at hlim
  exact hlim.congr (fun i => (hv (j i) (x i) (hx i)).symm)

def timeSq (p : StripPoint n) : ℝ := p.1^2

theorem timeSq_smooth : ContDiff ℝ ∞ (timeSq (n:=n)) := contDiff_fst.pow 2

theorem hess_continuous {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
  (((hf.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp))).continuousAt

theorem fixed_slice {g : StripPoint n → ℝ} {p : StripPoint n}
    (hg : ContDiffAt ℝ ∞ g p) : ContDiffAt ℝ ∞ (fun z => g (p.1,z)) p.2 :=
  hg.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

end StripPerturbation
open StripPerturbation

theorem LocalApproximation.strictize {A : Coord n → Bilinear n} {f : StripPoint n → ℝ}
    {D : Set (Coord n)} {F : ℕ → StripPoint n → ℝ}
    (h : LocalApproximation A f D F) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hD : IsCompact D)
    (hp : ∀ (j : ℕ) p, p ∈ Icc (0:ℝ) 1 ×ˢ D → ∀ r s w,
      0 ≤ mixedValue A (fun p => (1-1/((j:ℝ)+1))*F (φ j) p+(1/((j:ℝ)+1))*p.1^2)
        p r s w) :
    LocalApproximation A f D
      (fun j p => (1-1/((j:ℝ)+1))*F (φ j) p+(1/((j:ℝ)+1))*p.1^2) := by
  have hk : IsCompact (Icc (0:ℝ) 1 ×ˢ D) := isCompact_Icc.prod hD
  have hq : ContDiff ℝ ∞ (timeSq (n:=n)) := timeSq_smooth
  let W := fun (j : ℕ) (p : StripPoint n) => (1-δ j)*F (φ j) p+δ j*p.1^2
  have hw (j : ℕ) (p : StripPoint n) (hP : p ∈ Icc (0:ℝ) 1 ×ˢ D) :
      sliceH (W j) p = (1-δ j) • sliceH (F (φ j)) p + δ j • sliceH timeSq p :=
    mix_second (fixed_slice (h.smooth (φ j) p hP)) (fixed_slice (hq.contDiffAt (x:=p))) (δ j)
  change LocalApproximation A f D W
  constructor
  · intro j p hP
    exact (contDiffAt_const.mul (h.smooth (φ j) p hP)).add
      (contDiffAt_const.mul hq.contDiffAt)
  · exact mix_uniform hk hφ h.value
      (fun j p hP => (h.smooth j p hP).continuousAt.continuousWithinAt)
      hq.continuous.continuousOn (fun _ _ _ => rfl)
  · exact mix_uniform hk hφ h.first
      (fun j p hP => ((h.smooth j p hP).fderiv_right (m:=∞)
        (by simp)).continuousAt.continuousWithinAt)
      (hq.continuous_fderiv (by simp)).continuousOn (fun j p hP =>
        mix_first ((h.smooth (φ j) p hP).differentiableAt (by simp))
          (hq.differentiable (by simp) p) (δ j))
  · obtain ⟨B,hB⟩ := h.bound
    have hh : ContinuousOn (fderiv ℝ (fderiv ℝ timeSq)) (Icc (0:ℝ) 1 ×ˢ D) :=
      fun p _ => (hess_continuous (hq.contDiffAt (x:=p))).continuousWithinAt
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
      (f:=fderiv ℝ (fderiv ℝ (timeSq (n:=n)))) hh
    refine ⟨B+C,fun j p hP => ?_⟩
    have he : fderiv ℝ (fderiv ℝ (W j)) p =
        (1-δ j) • fderiv ℝ (fderiv ℝ (F (φ j))) p + δ j • fderiv ℝ (fderiv ℝ timeSq) p :=
      mix_second (h.smooth (φ j) p hP) hq.contDiffAt (δ j)
    rw [he]
    refine (mix_norm j (fderiv ℝ (fderiv ℝ (F (φ j))) p)
      (fderiv ℝ (fderiv ℝ (timeSq (n:=n))) p)).trans ?_
    exact add_le_add (hB (φ j) p hP) (hC p hP)
  · intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := by rcases hs with rfl|rfl <;> simp
    refine mix_uniform (q := fun z => sliceH timeSq (s,z)) hD hφ (h.ends s hs)
      ?_ ?_ (fun j z hz => hw j (s,z) ⟨hs',hz⟩)
    · exact fun j z hz => (hess_continuous
        (fixed_slice (h.smooth j (s,z) ⟨hs',hz⟩))).continuousWithinAt
    · exact fun z _ => (hess_continuous
        (fixed_slice (hq.contDiffAt (x:=(s,z))))).continuousWithinAt
  · intro p hP hd a b
    have hP' : p ∈ Icc (0:ℝ) 1 ×ˢ D := ⟨Ioo_subset_Icc_self hP.1,hP.2⟩
    have ht := (h.space p hP hd a b).comp hφ
    have hlim := ((tendsto_const_nhds (x:=(1:ℝ))).sub δ_tends).mul ht |>.add
      (δ_tends.mul_const (sliceH timeSq p a b))
    rw [sub_zero,one_mul,zero_mul,add_zero] at hlim
    apply hlim.congr
    intro j
    rw [hw j p hP']
    rfl
  · intro ε hε
    filter_upwards with j
    intro p hP r s w
    exact (neg_nonpos.mpr (by positivity)).trans (hp j p hP r s w)

/-- Positivity can be enforced without losing any of the local
approximation properties or smoothness at arbitrary real times. -/
theorem strictize_approximation [BorelSpace Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] {U : ℝ → Y → ℝ} {V : ℕ → ℝ → Y → ℝ}
    (hΩ : Kahler Ω)
    (hs : ∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (V j)) p)
    (h : ∀ (c : Patch n Y) (K : Set (Coord n)), IsCompact K → K ⊆ c.dom →
      LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (V j))) :
    ∃ W : ℕ → ℝ → Y → ℝ, (∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (W j)) p) ∧ StripApproximation Ω U W := by
  obtain ⟨φ,hφ,hp⟩ := strictize_subseq hΩ hs h
  let W := fun (j : ℕ) t y => (1-δ j)*V (φ j) t y+δ j*t^2
  have hw (j : ℕ) (c : Patch n Y) (p : StripPoint n) (hP : p.2 ∈ c.dom) :
      ContDiffAt ℝ ∞ (localPath c (W j)) p :=
    (contDiffAt_const.mul (hs (φ j) c p hP)).add
      (contDiffAt_const.mul (contDiffAt_fst.pow 2))
  refine ⟨W,hw,fun j c p hP => hw j c p hP.2,hp,?_⟩
  intro c K hk hK
  refine (h c K hk hK).strictize hφ hk ?_
  exact fun j p hP => (hp j c p ⟨hP.1,hK hP.2⟩).mixed

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
