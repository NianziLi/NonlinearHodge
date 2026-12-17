import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.Mabuchi.StripSumUniform
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripSum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι]

abbrev D (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev H (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] D E

def error (a : D E) (b : H E) (c : ℝ) (d : D E) : H E :=
  a.smulRight d + (c • b + d.smulRight a)

theorem error_continuous :
    Continuous (fun p : D E × H E × ℝ × D E => error p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let : NormedAddCommGroup (H E) := inferInstance
  have h : Continuous (fun p : D E × D E => p.1.smulRight p.2) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := D E)).continuous
  exact (h.comp (continuous_fst.prodMk continuous_snd.snd.snd)).add
    ((continuous_snd.snd.fst.smul continuous_snd.fst).add
      (h.comp (continuous_snd.snd.snd.prodMk continuous_fst)))

variable {x : E} {f g : E → ℝ}

theorem hess_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x =
      f x • fderiv ℝ (fderiv ℝ g) x +
        error (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) (g x) (fderiv ℝ g x) := by
  have he : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with y h₁ h₂
    exact fderiv_fun_mul (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  have hd := ((hf.differentiableAt (by simp)).hasFDerivAt.smul
    (((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul
      (((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt))
  rw [he.fderiv_eq,error,← add_assoc]
  exact hd.fderiv

theorem hess_sum {a : ι → E → ℝ} (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i, a i y)) x = ∑ i, fderiv ℝ (fderiv ℝ (a i)) x := by
  have he : fderiv ℝ (fun y => ∑ i, a i y) =ᶠ[𝓝 x] fun y => ∑ i, fderiv ℝ (a i) y := by
    have hh : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ 1 (a i) y :=
      Filter.eventually_all.mpr fun i => ((ha i).of_le (by simp)).eventually (by simp)
    filter_upwards [hh] with y hy
    exact fderiv_fun_sum (A := a) fun i _ => (hy i).differentiableAt (by simp)
  rw [he.fderiv_eq]
  exact fderiv_fun_sum (A := fun i => fderiv ℝ (a i)) fun i _ =>
    ((ha i).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

def blend (a g : ι → E → ℝ) : E → ℝ := fun y => ∑ i, a i y * g i y

theorem first_blend {a u : ι → E → ℝ} (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i) x) :
    fderiv ℝ (blend a u) x =
      ∑ i, (a i x • fderiv ℝ (u i) x + u i x • fderiv ℝ (a i) x) := by
  unfold blend
  rw [fderiv_fun_sum (A := fun i y => a i y * u i y)
    (fun i _ => ((ha i).mul (hu i)).differentiableAt (by simp))]
  exact Finset.sum_congr rfl fun i _ =>
    fderiv_fun_mul ((ha i).differentiableAt (by simp)) ((hu i).differentiableAt (by simp))

theorem second_blend {a u : ι → E → ℝ} (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i) x) :
    fderiv ℝ (fderiv ℝ (blend a u)) x =
      (∑ i, a i x • fderiv ℝ (fderiv ℝ (u i)) x) +
      ∑ i, error (fderiv ℝ (a i) x) (fderiv ℝ (fderiv ℝ (a i)) x)
        (u i x) (fderiv ℝ (u i) x) := by
  unfold blend
  rw [hess_sum (a := fun i y => a i y * u i y) (fun i => (ha i).mul (hu i)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hess_mul (ha i) (hu i)

theorem partition_derivs {a : ι → E → ℝ} (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x)
    (hs : ∀ y, ∑ i, a i y = 1) :
    (∑ i, fderiv ℝ (a i) x) = 0 ∧ (∑ i, fderiv ℝ (fderiv ℝ (a i)) x) = 0 := by
  have he : (fun y => ∑ i, a i y) = fun _ => (1:ℝ) := funext hs
  rw [← fderiv_fun_sum (u := Finset.univ) (A := a)
    (fun i _ => (ha i).differentiableAt (by simp)),← hess_sum ha,he]
  simp

theorem error_cancel {a : ι → E → ℝ} (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x)
    (hs : ∀ y, ∑ i, a i y = 1) (c : ℝ) (d : D E) :
    (∑ i, error (fderiv ℝ (a i) x) (fderiv ℝ (fderiv ℝ (a i)) x) c d) = 0 := by
  obtain ⟨h₁,h₂⟩ := partition_derivs ha hs
  ext v w
  have e₁ := DFunLike.congr_fun h₁ v
  have e₂ := DFunLike.congr_fun h₁ w
  have e₃ := DFunLike.congr_fun (DFunLike.congr_fun h₂ v) w
  simp only [sum_apply,zero_apply] at e₁ e₂ e₃
  simp only [error,sum_apply,ContinuousLinearMap.smulRight_apply,add_apply,smul_apply,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,e₁,e₂,e₃,
    mul_zero,zero_mul,add_zero,zero_apply]

end StripSum
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripSum

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] [Nonempty ι] {K : Set E}
    {a : ι → E → ℝ} {u : ι → ℕ → E → ℝ} {f : E → ℝ} {g : E → D E}

omit [NormedSpace ℝ E] in
theorem uniform_blend (hK : IsCompact K) (ha : ∀ i, ContinuousOn (a i) K)
    (hs : ∀ x, ∑ i, a i x = 1)
    {v : ι → ℕ → E → F} {w : E → F} (hv : ∀ i j, ContinuousOn (v i j) K)
    (h : ∀ i, TendstoUniformlyOn (v i) w atTop K) :
    TendstoUniformlyOn (fun j x => ∑ i, a i x • v i j x) w atTop K := by
  let k : ι := Classical.choice inferInstance
  have hw := (h k).continuousOn (Eventually.of_forall (hv k)).frequently
  apply Moves.uniform _ hK hw
  intro j hj x p hp hx ht
  have htp := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hx⟩
  have he : (∑ i, a i p • w p) = w p := by rw [← Finset.sum_smul,hs,one_smul]
  conv_rhs => rw [← he]
  exact tendsto_finsetSum _ fun i _ =>
    ((ha i p hp).tendsto.comp htp).smul (uniform_moves (h i) (hv i) j hj x p hp hx ht)

theorem uniform_first (hK : IsCompact K) (ha : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (a i) x)
    (hs : ∀ x, ∑ i, a i x = 1)
    (hu : ∀ i j, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i j) x)
    (hv : ∀ i, TendstoUniformlyOn (u i) f atTop K)
    (hg : ∀ i, TendstoUniformlyOn (fun j => fderiv ℝ (u i j)) g atTop K) :
    TendstoUniformlyOn (fun j => fderiv ℝ (blend a (fun i => u i j))) g atTop K := by
  let k : ι := Classical.choice inferInstance
  have hdu (i j) : ContinuousOn (fderiv ℝ (u i j)) K :=
    fun x hx => ((hu i j x hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hw := (hg k).continuousOn (Eventually.of_forall (hdu k)).frequently
  apply Moves.uniform _ hK hw
  intro j hj x p hp hx ht
  have he : (∑ i, (a i p • g p + f p • fderiv ℝ (a i) p)) = g p := by
    rw [Finset.sum_add_distrib,← Finset.sum_smul,hs,one_smul,← Finset.smul_sum,
      (partition_derivs (fun i => ha i p hp) hs).1,smul_zero,add_zero]
  conv_rhs => rw [← he]
  have hd (l : ℕ) := first_blend (fun i => ha i (x l) (hx l)) (fun i => hu i (j l) (x l) (hx l))
  simp_rw [hd]
  apply tendsto_finsetSum
  intro i _
  exact (((ha i p hp).continuousAt.tendsto.comp ht).smul
    (uniform_moves (hg i) (hdu i) j hj x p hp hx ht)).add
      ((uniform_moves (hv i) (fun j y hy => (hu i j y hy).continuousAt.continuousWithinAt)
        j hj x p hp hx ht).smul
        (((ha i p hp).fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp ht))

def errSum (a : ι → E → ℝ) (u : ι → ℕ → E → ℝ) (j : ℕ) (x : E) : H E :=
  ∑ i, error (fderiv ℝ (a i) x) (fderiv ℝ (fderiv ℝ (a i)) x) (u i j x)
    (fderiv ℝ (u i j) x)

private theorem tendsto_error {w : ℕ → D E} {v : ℕ → H E} {x : ℕ → ℝ} {y : ℕ → D E}
    {w₀ : D E} {v₀ : H E} {x₀ : ℝ} {y₀ : D E}
    (hw : Tendsto w atTop (𝓝 w₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun j => error (w j) (v j) (x j) (y j)) atTop (𝓝 (error w₀ v₀ x₀ y₀)) := by
  have ht := hw.prodMk_nhds (hv.prodMk_nhds (hx.prodMk_nhds hy))
  have hh := (error_continuous (E := E)).tendsto (w₀,v₀,x₀,y₀)
  have h := hh.comp ht
  exact h

omit [Nonempty ι] in
theorem error_moves (ha : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (a i) x)
    (hs : ∀ x, ∑ i, a i x = 1)
    (hu : ∀ i j, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i j) x)
    (hv : ∀ i, TendstoUniformlyOn (u i) f atTop K)
    (hg : ∀ i, TendstoUniformlyOn (fun j => fderiv ℝ (u i j)) g atTop K) :
    Moves K (errSum a u) (fun _ => 0) := by
  intro j hj x p hp hx ht
  have he := error_cancel (fun i => ha i p hp) hs (f p) (g p)
  have hh (i : ι) : Tendsto
      (fun l => error (fderiv ℝ (a i) (x l)) (fderiv ℝ (fderiv ℝ (a i)) (x l))
        (u i (j l) (x l)) (fderiv ℝ (u i (j l)) (x l))) atTop
      (𝓝 (error (fderiv ℝ (a i) p) (fderiv ℝ (fderiv ℝ (a i)) p) (f p) (g p))) := by
    have hc := (ha i p hp).fderiv_right (m := ∞) (by simp)
    have h₁ := hc.continuousAt.tendsto.comp ht
    have h₂ := (hc.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp ht
    have h₃ := uniform_moves (hv i) (fun j y hy => (hu i j y hy).continuousAt.continuousWithinAt)
      j hj x p hp hx ht
    have h₄ := uniform_moves (hg i) (fun j y hy => ((hu i j y hy).fderiv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt) j hj x p hp hx ht
    have hh := tendsto_error h₁ h₂ h₃ h₄
    exact hh
  let : NormedAddCommGroup (H E) := inferInstance
  have htot := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hh i)
  rw [he] at htot
  exact htot

omit [Nonempty ι] in
theorem uniform_error (hK : IsCompact K) (ha : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (a i) x)
    (hs : ∀ x, ∑ i, a i x = 1)
    (hu : ∀ i j, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i j) x)
    (hv : ∀ i, TendstoUniformlyOn (u i) f atTop K)
    (hg : ∀ i, TendstoUniformlyOn (fun j => fderiv ℝ (u i j)) g atTop K) :
    TendstoUniformlyOn (errSum a u) (fun _ => 0) atTop K :=
  (error_moves ha hs hu hv hg).uniform hK continuousOn_const

omit [Nonempty ι] in
theorem error_cont (ha : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (a i) x)
    (hu : ∀ i j, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i j) x) (j : ℕ) :
    ContinuousOn (errSum a u j) K := by
  let : NormedAddCommGroup (H E) := inferInstance
  apply continuousOn_finsetSum
  intro i _ p hp
  have h := (ha i p hp).fderiv_right (m := ∞) (by simp)
  have h' := (hu i j p hp).fderiv_right (m := ∞) (by simp)
  exact (error_continuous.continuousAt.comp (h.continuousAt.prodMk
    ((h.fderiv_right (m := ∞) (by simp)).continuousAt.prodMk
    ((hu i j p hp).continuousAt.prodMk h'.continuousAt)))).continuousWithinAt

end StripSum
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripSum

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

variable {n : ℕ} {K : Set (Coord n)} {f : StripPoint n → ℝ} {p : StripPoint n}

theorem slice_eval (hf : ContDiffAt ℝ ∞ f p) (x y : Coord n) :
    sliceH f p x y = fderiv ℝ (fderiv ℝ f) p (0,x) (0,y) := by
  let T := fun z : Coord n => (p.1,z)
  have ht : ContDiffAt ℝ ∞ T p.2 := contDiffAt_const.prodMk contDiffAt_id
  have he : fderiv ℝ T = fun _ => ContinuousLinearMap.inr ℝ ℝ (Coord n) :=
    funext fun z => (hasFDerivAt_prodMk_right p.1 z).fderiv
  change fderiv ℝ (fderiv ℝ (f ∘ T)) p.2 x y = _
  rw [secondChain f T p.2 hf ht,he,fderiv_fun_const]
  change fderiv ℝ f p 0 + _ = _
  rw [map_zero,zero_add]
  rfl

variable {ι : Type*} [Fintype ι] {a : ι → StripPoint n → ℝ}
  {u : ι → ℕ → StripPoint n → ℝ} {j : ℕ}

theorem smooth_blend (ha : ∀ i, ContDiffAt ℝ ∞ (a i) p)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i j) p) :
    ContDiffAt ℝ ∞ (blend a (fun i => u i j)) p :=
  ContDiffAt.sum fun i _ => (ha i).mul (hu i)

theorem slice_blend (ha : ∀ i, ContDiffAt ℝ ∞ (a i) p)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i j) p) (x y : Coord n) :
    sliceH (blend a (fun i => u i j)) p x y =
      (∑ i, a i p * sliceH (u i j) p x y) + errSum a u j p (0,x) (0,y) := by
  rw [slice_eval (smooth_blend ha hu),second_blend ha hu]
  simp only [add_apply,sum_apply,smul_apply,smul_eq_mul,fun i => slice_eval (hu i) x y]
  simp only [errSum,sum_apply]

theorem slice_norm (ha : ∀ i, ContDiffAt ℝ ∞ (a i) p)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i j) p) :
    dist (∑ i, a i p • sliceH (u i j) p) (sliceH (blend a (fun i => u i j)) p) ≤
      ‖errSum a u j p‖ := by
  let : NormedAddCommGroup (H (Coord n)) := inferInstance
  let : NormedAddCommGroup (H (StripPoint n)) := inferInstance
  have hd (x y : H (Coord n)) : dist x y = ‖x-y‖ := dist_eq_norm x y
  rw [dist_comm,hd]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro x hx
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro y hy
  simp only [sub_apply,sum_apply,smul_apply,smul_eq_mul,slice_blend ha hu,
    add_sub_cancel_left]
  simpa [Prod.norm_def,hx,hy] using (errSum a u j p).le_opNorm₂ (0,x) (0,y)

variable {A : Coord n → Bilinear n}
   (h : ∀ i, LocalApproximation A f K (u i))
   (ha : ∀ i, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, ContDiffAt ℝ ∞ (a i) p)
   (hs : ∀ p, ∑ i, a i p = 1)

include h ha hs in
theorem blend_error (hK : IsCompact K) :
    TendstoUniformlyOn (errSum a u) (fun _ => 0) atTop (Icc (0:ℝ) 1 ×ˢ K) :=
  uniform_error (isCompact_Icc.prod hK) ha hs
    (fun i => (h i).smooth) (fun i => (h i).value) (fun i => (h i).first)

include h ha hs in
theorem blend_space (hK : IsCompact K) (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ K)
    (hd : DifferentiableAt ℝ (fderiv ℝ f) p) (x y : Coord n) :
    Tendsto (fun j => sliceH (blend a (fun i => u i j)) p x y) atTop (𝓝 (sliceH f p x y)) := by
  have hp' : p ∈ Icc (0:ℝ) 1 ×ˢ K := ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
  have he := (blend_error h ha hs hK).tendsto_at hp'
  have hc : Continuous (fun H : H (StripPoint n) => H (0,x) (0,y)) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have ht : Tendsto (fun j => errSum a u j p (0,x) (0,y)) atTop (𝓝 0) :=
    (hc.tendsto _).comp he
  have hh := tendsto_finsetSum (Finset.univ : Finset ι)
    (fun i _ => ((h i).space p hp hd x y).const_mul (a i p))
  rw [← Finset.sum_mul,hs,one_mul] at hh
  have hr := hh.add ht
  rw [add_zero] at hr
  exact hr.congr' (Eventually.of_forall fun j =>
    (slice_blend (fun i => ha i p hp') (fun i => (h i).smooth j p hp') x y).symm)

include h ha hs in
theorem blend_ends [Nonempty ι] (hK : IsCompact K) (s : ℝ) (he : endTime s) :
    TendstoUniformlyOn (fun j z => sliceH (blend a (fun i => u i j)) (s,z))
      (fun z => sliceH f (s,z)) atTop K := by
  have hs' : s ∈ Icc (0:ℝ) 1 := by rcases he with rfl|rfl <;> simp
  have hi (z) (hz : z ∈ K) : (s,z) ∈ Icc (0:ℝ) 1 ×ˢ K := ⟨hs',hz⟩
  have hc (i : ι) (j : ℕ) : ContinuousOn (fun z => sliceH (u i j) (s,z)) K := by
    intro z hz
    have h₀ : ContDiffAt ℝ ∞ (fun w => u i j (s,w)) z :=
      ((h i).smooth j _ (hi z hz)).comp z (contDiffAt_const.prodMk contDiffAt_id)
    exact ((h₀.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hw (i : ι) : ContinuousOn (fun z => a i (s,z)) K := by
    intro z hz
    exact ((ha i _ (hi z hz)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  let : NormedAddCommGroup (H (Coord n)) := inferInstance
  let : NormedSpace ℝ (H (Coord n)) := inferInstance
  let : NormedAddCommGroup (H (StripPoint n)) := inferInstance
  have hh := uniform_blend (F := H (Coord n)) (v := fun i j z => sliceH (u i j) (s,z))
    (w := fun z => sliceH f (s,z)) hK hw (fun z => hs (s,z)) hc (fun i => (h i).ends s he)
  refine (Metric.tendstoUniformlyOn_iff (α := H (Coord n))).mpr fun ε hε => ?_
  have hδ : 0 < ε/2 := by positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := H (Coord n))).mp hh _ hδ,
    (Metric.tendstoUniformlyOn_iff (α := H (StripPoint n))).mp (blend_error h ha hs hK) _ hδ] with j hj hj' z hz
  have k := hj' (s,z) (hi z hz)
  simp only [dist_zero_left] at k
  refine (dist_triangle _ (∑ i, a i (s,z) • sliceH (u i j) (s,z)) _).trans_lt ?_
  exact (add_lt_add (hj z hz) ((slice_norm (fun i => ha i _ (hi z hz))
    (fun i => (h i).smooth j _ (hi z hz))).trans_lt k)).trans_eq (add_halves ε)

end StripSum
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripSum

variable {n : ℕ} {K : Set (Coord n)} {f : StripPoint n → ℝ}
    {ι : Type*} [Fintype ι] {a : ι → StripPoint n → ℝ}
    {u : ι → ℕ → StripPoint n → ℝ} {A : Coord n → Bilinear n}

private theorem small_error {B : H (StripPoint n)} {ε : ℝ}
    (h : ‖B‖ ≤ ε) (r : ℝ) (w : Coord n) {M : ℝ} (hr : r^2 + ‖w‖^2 ≤ M) :
    -(ε*M) ≤ B (r,w) (r,w) := by
  have hp : 0 ≤ ε := le_trans (norm_nonneg B) h
  have hw : ‖(r,w)‖ ^ 2 ≤ M := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    rcases le_total |r| ‖w‖ with hl|hl
    · rw [max_eq_right hl]
      linarith [sq_nonneg r]
    rw [max_eq_left hl,sq_abs]
    linarith [sq_nonneg ‖w‖]
  have hh := B.le_opNorm₂ (r,w) (r,w)
  rw [mul_assoc,← sq,Real.norm_eq_abs] at hh
  exact (abs_le.mp (hh.trans (mul_le_mul h hw (sq_nonneg _) hp))).1

variable (h : ∀ i, LocalApproximation A f K (u i))
   (ha : ∀ i, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, ContDiffAt ℝ ∞ (a i) p)
   (hs : ∀ p, ∑ i, a i p = 1)
   (hn : ∀ i p, 0 ≤ a i p)

include h ha hs hn in
theorem blend_lower (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, ∀ (r s : ℝ) (w : Coord n),
      -(ε * (r^2 + s^2 + ‖w‖^2)) ≤ mixedValue A (blend a (fun i => u i j)) p r s w := by
  let : NormedAddCommGroup (H (StripPoint n)) := inferInstance
  have hd : 0 < ε/3 := by positivity
  have hall := Filter.eventually_all.mpr (fun i => (h i).lower (ε/3) hd)
  filter_upwards [hall,(Metric.tendstoUniformlyOn_iff (α := H (StripPoint n))).mp (blend_error h ha hs hK) _ hd]
    with j hj he p hp r s w
  have he' := he p hp
  rw [dist_zero_left] at he'
  let M := r^2 + s^2 + ‖w‖^2
  have h₁ : r^2 + ‖w‖^2 ≤ M := by unfold M; linarith [sq_nonneg s]
  have h₂ : s^2 + ‖Complex.I • w‖^2 ≤ M := by
    rw [norm_smul,Complex.norm_I,one_mul]
    unfold M
    linarith [sq_nonneg r]
  have ht : -(ε/3*M) ≤ ∑ i, a i p * mixedValue A (u i j) p r s w := by
    calc
      _ = ∑ i, a i p * (-(ε/3*M)) := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hj i p hp r s w) (hn i p)
  have h₃ := small_error he'.le r w h₁
  have h₄ := small_error he'.le s (Complex.I • w) h₂
  have hform := second_blend (fun i => ha i p hp) (fun i => (h i).smooth j p hp)
  change _ = _ + errSum a u j p at hform
  unfold mixedValue at ht ⊢
  rw [hform]
  simp only [mul_add,Finset.sum_add_distrib] at ht
  rw [← Finset.sum_mul,hs,one_mul] at ht
  simp only [add_apply,sum_apply,smul_apply,smul_eq_mul]
  unfold M at ht h₃ h₄
  linarith only [ht,h₃,h₄]

include h ha hs hn in
theorem blend_bound (hK : IsCompact K) :
    ∃ C : ℝ, ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K,
      ‖fderiv ℝ (fderiv ℝ (blend a (fun i => u i j))) p‖ ≤ C := by
  let : NormedAddCommGroup (H (StripPoint n)) := inferInstance
  let : NormedSpace ℝ (H (StripPoint n)) := inferInstance
  obtain ⟨B,hB⟩ := uniform_bound (F := H (StripPoint n)) (u := errSum a u) (blend_error h ha hs hK) (isCompact_Icc.prod hK)
    (error_cont ha (fun i => (h i).smooth))
  choose C hC using fun i => (h i).bound
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨M+B,fun j p hp => ?_⟩
  rw [second_blend (fun i => ha i p hp) (fun i => (h i).smooth j p hp)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hB j p hp))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, a i p * M := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_of_nonneg (hn _ _)]
      exact mul_le_mul_of_nonneg_left ((hC i j p hp).trans (hM (Set.mem_range_self i))) (hn i p)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

include h ha hs hn in
theorem blended [Nonempty ι] (hK : IsCompact K) :
    LocalApproximation A f K (fun j => blend a (fun i => u i j)) := by
  have hu := fun i => (h i).smooth
  refine ⟨fun j p hp => smooth_blend (fun i => ha i p hp) (fun i => hu i j p hp),?_,
    uniform_first (isCompact_Icc.prod hK) ha hs hu (fun i => (h i).value) (fun i => (h i).first),
    blend_bound h ha hs hn hK,blend_ends h ha hs hK,fun _ => blend_space h ha hs hK,
    blend_lower h ha hs hn hK⟩
  exact uniform_blend (isCompact_Icc.prod hK)
    (fun i p hp => (ha i p hp).continuousAt.continuousWithinAt) hs
    (fun i j p hp => (hu i j p hp).continuousAt.continuousWithinAt) (fun i => (h i).value)

end StripSum
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace LocalApproximation

variable {n : ℕ} {A : Coord n → Bilinear n} {D K : Set (Coord n)}
    {f g : StripPoint n → ℝ} {F G : ℕ → StripPoint n → ℝ}

theorem mono (h : LocalApproximation A f D F) (hK : K ⊆ D) : LocalApproximation A f K F := by
  have hm : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, p ∈ Icc (0:ℝ) 1 ×ˢ D :=
    fun _ hp => ⟨hp.1,hK hp.2⟩
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨fun j p hp => h.smooth j p (hm _ hp),h.value.mono (fun {_} => hm _),h.first.mono (fun {_} => hm _),
    ⟨C,fun j p hp => hC j p (hm _ hp)⟩,fun s hs => (h.ends s hs).mono hK,
    fun p hp => h.space p ⟨hp.1,hK hp.2⟩,fun ε hε =>
      (h.lower ε hε).mono fun _ hj p hp => hj p (hm _ hp)⟩

theorem empty : LocalApproximation A f ∅ F := by
  refine ⟨fun _ _ hp => hp.2.elim,?_,?_,⟨0,fun _ _ hp => hp.2.elim⟩,
    fun _ _ => tendstoUniformlyOn_empty,fun _ hp => hp.2.elim,
    fun _ _ => Eventually.of_forall fun _ _ hp => hp.2.elim⟩ <;>
    rw [prod_empty] <;> exact tendstoUniformlyOn_empty

private theorem uniform_union {X Z : Type} [UniformSpace Z] {v : ℕ → X → Z}
    {u : X → Z} {S T R : Set X}
    (h : TendstoUniformlyOn v u atTop S) (h' : TendstoUniformlyOn v u atTop T)
    (hr : R ⊆ S ∪ T) : TendstoUniformlyOn v u atTop R := by
  intro ε hε
  filter_upwards [h ε hε,h' ε hε] with i hi hi' x hx
  exact (hr hx).elim (hi x) (hi' x)

theorem union (h : LocalApproximation A f D F) (k : LocalApproximation A f K F) :
    LocalApproximation A f (D ∪ K) F := by
  have hu : Icc (0:ℝ) 1 ×ˢ (D ∪ K) ⊆ (Icc (0:ℝ) 1 ×ˢ D) ∪ (Icc (0:ℝ) 1 ×ˢ K) :=
    fun _ hp => hp.2.imp (fun he => ⟨hp.1,he⟩) (fun he => ⟨hp.1,he⟩)
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨B,hB⟩ := k.bound
  refine ⟨fun i p hp => (hu hp).elim (h.smooth i p) (k.smooth i p),
    uniform_union h.value k.value hu,uniform_union h.first k.first hu,
    ⟨max C B,fun i p hp => (hu hp).elim (fun hd => le_max_of_le_left (hC i p hd))
      (fun hk => le_max_of_le_right (hB i p hk))⟩,
    fun s hs => uniform_union (h.ends s hs) (k.ends s hs) Subset.rfl,
    fun p hp => hp.2.elim (fun hd => h.space p ⟨hp.1,hd⟩)
      (fun hk => k.space p ⟨hp.1,hk⟩),?_⟩
  intro ε hε
  filter_upwards [h.lower ε hε,k.lower ε hε] with j hj hj' p hp
  exact (hu hp).elim (hj p) (hj' p)

private theorem eq_slice {p : StripPoint n} (h : f =ᶠ[𝓝 p] g) :
    sliceH f p = sliceH g p := by
  have he : (fun w => f (p.1,w)) =ᶠ[𝓝 p.2] fun w => g (p.1,w) :=
    (continuousAt_const.prodMk continuousAt_id).eventually h
  exact he.fderiv.fderiv_eq

theorem congr_on (h : LocalApproximation A f K F)
    (hf : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, f =ᶠ[𝓝 p] g)
    (hF : ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, F j =ᶠ[𝓝 p] G j) :
    LocalApproximation A g K G := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨fun j p hp => (h.smooth j p hp).congr_of_eventuallyEq (hF j p hp).symm,
    ?_,?_,⟨C,?_⟩,?_,?_,?_⟩
  · refine (h.value.congr (F' := G) (Eventually.of_forall fun j p hp =>
      (hF j p hp).eq_of_nhds)).congr_right ?_
    exact fun p hp => (hf p hp).eq_of_nhds
  · refine (h.first.congr (F' := fun j => fderiv ℝ (G j))
      (Eventually.of_forall fun j p hp => (hF j p hp).fderiv_eq)).congr_right ?_
    exact fun p hp => (hf p hp).fderivWithin_eq_of_nhds
  · intro j p hp
    rw [← (hF j p hp).fderiv.fderiv_eq]
    exact hC _ _ hp
  · intro s hs
    have ht : s ∈ Icc (0:ℝ) 1 := by rcases hs with rfl|rfl <;> simp
    refine ((h.ends s hs).congr (F' := fun j z => sliceH (G j) (s,z))
      (Eventually.of_forall fun j z hz => eq_slice (hF j (s,z) ⟨ht,hz⟩))).congr_right ?_
    exact fun z hz => eq_slice (hf (s,z) ⟨ht,hz⟩)
  · intro p hp hd x y
    have hs : p ∈ Icc (0:ℝ) 1 ×ˢ K := ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
    have hv := h.space p hp (hd.congr_of_eventuallyEq (hf p hs).fderiv) x y
    rw [← eq_slice (hf p hs)]
    exact hv.congr fun i => by rw [eq_slice (hF i p hs)]
  · intro ε hε
    filter_upwards [h.lower ε hε] with j hj p hp r s w
    unfold mixedValue
    rw [← (hF j p hp).fderiv.fderiv_eq]
    exact hj _ hp r s w

theorem congr (h : LocalApproximation A f K F)
    (hf : ∀ p : StripPoint n, p.2 ∈ K → f =ᶠ[𝓝 p] g)
    (hF : ∀ j (p : StripPoint n), p.2 ∈ K → F j =ᶠ[𝓝 p] G j) :
    LocalApproximation A g K G :=
  h.congr_on (fun p hp => hf p hp.2) (fun j p hp => hF j p hp.2)

end LocalApproximation
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

