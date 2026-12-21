import NonlinearBKNMorphism.Examples.Subfibrations.HiggsDerivatives
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsLocalLimit

/-!
# Local convergence in finite differentiability classes

We keep track of all directional derivatives of orders up to a fixed
integer. Smooth superposition preserves this notion of convergence. For
real-valued functions convergence of the Laplacians upgrades it by one order.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian Metric
open scoped ContDiff Topology Uniformity

namespace Planar


variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : Set ℂ} {u v : ℕ → ℂ → E} {f g : ℂ → E} {k : ℕ}

def SmoothTerms (U : Set ℂ) (u : ℕ → ℂ → E) : Prop :=
  ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (u n) z

def Converges (U : Set ℂ) : ℕ → (ℕ → ℂ → E) → (ℂ → E) → Prop
  | 0, u, f => SmoothTerms U u ∧ TendstoLocallyUniformlyOn u f atTop U
  | n+1, u, f => Converges U n u f ∧
    (∀ z ∈ U, DifferentiableAt ℝ f z) ∧
    ∀ w, Converges U n (fun m => dirDeriv w (u m)) (dirDeriv w f)

namespace Converges

theorem base (h : Converges U k u f) : SmoothTerms U u ∧ TendstoLocallyUniformlyOn u f atTop U := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih h.1

theorem smooth (h : Converges U k u f) : SmoothTerms U u := h.base.1

theorem localUniform (h : Converges U k u f) : TendstoLocallyUniformlyOn u f atTop U := h.base.2

theorem lower (h : Converges U (k+1) u f) : Converges U k u f := h.1

theorem diff (h : Converges U (k+1) u f) : ∀ z ∈ U, DifferentiableAt ℝ f z := h.2.1

theorem deriv (h : Converges U (k+1) u f) (w : ℂ) :
    Converges U k (fun m => dirDeriv w (u m)) (dirDeriv w f) := h.2.2 w

theorem continuous (h : Converges U k u f) : ContinuousOn f U :=
  h.localUniform.continuousOn (Eventually.frequently (Eventually.of_forall
    fun n z hz => (h.smooth n z hz).continuousAt.continuousWithinAt))

theorem regular (h : Converges U k u f) (hU : IsOpen U) (z : ℂ) (hz : z ∈ U) :
    ContDiffAt ℝ k f z := by
  induction k generalizing f u with
  | zero => simpa only [Nat.cast_zero] using (contDiffAt_zero (𝕜 := ℝ) (f := f) (x := z)).mpr ⟨U,hU.mem_nhds hz,h.continuous⟩
  | succ n ih =>
    exact contDiffAt_of_dirDeriv (Eventually.mono (hU.mem_nhds hz : ∀ᶠ y in 𝓝 z, y ∈ U) (fun y hy => h.diff y hy))
      (ih (h.deriv 1)) (ih (h.deriv I))


theorem congr (h : Converges U k u f) (hU : IsOpen U)
    (he : ∀ n, EqOn (u n) (v n) U) (hf : EqOn f g U) : Converges U k v g := by
  have hn (n : ℕ) (x : ℂ) (hx : x ∈ U) : u n =ᶠ[𝓝 x] v n :=
    Eventually.mono (hU.mem_nhds hx : ∀ᶠ y in 𝓝 x, y ∈ U) (fun _ hy => he n hy)
  have ho (x : ℂ) (hx : x ∈ U) : f =ᶠ[𝓝 x] g :=
    Eventually.mono (hU.mem_nhds hx : ∀ᶠ y in 𝓝 x, y ∈ U) (fun _ hy => hf hy)
  induction k generalizing f g u v with
  | zero =>
    exact ⟨fun n x hx => (h.smooth n x hx).congr_of_eventuallyEq (hn n x hx).symm,
      (h.localUniform.congr he).congr_right hf⟩
  | succ n ih =>
    refine ⟨ih h.lower he hf hn ho, fun x hx => (h.diff x hx).congr_of_eventuallyEq
      (ho x hx).symm, ?_⟩
    intro w
    exact ih (h.deriv w)
      (fun i z hz => (dirDeriv_congr w (hn i z hz)).eq_of_nhds)
      (fun z hz => (dirDeriv_congr w (ho z hz)).eq_of_nhds)
      (fun i z hz => dirDeriv_congr w (hn i z hz))
      (fun z hz => dirDeriv_congr w (ho z hz))

theorem reindex (h : Converges U k u f) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Converges U k (fun n => u (a n)) f := by
  induction k generalizing f u with
  | zero =>
    refine ⟨fun n => h.smooth (a n),Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
    intro ε hε x hx
    obtain ⟨t,ht,h'⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h.localUniform ε hε x hx
    exact ⟨t,ht,ha.eventually h'⟩
  | succ n ih => exact ⟨ih h.lower,h.diff,fun w => ih (h.deriv w)⟩

theorem unshift (h : Converges U k (fun n => u (n+1)) f) (hu : SmoothTerms U u) :
    Converges U k u f := by
  induction k generalizing f u with
  | zero =>
    refine ⟨hu,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
    intro ε hε x hx
    obtain ⟨t,ht,h'⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h.localUniform ε hε x hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp h'
    refine ⟨t,ht,eventually_atTop.mpr ⟨N+1,?_⟩⟩
    rintro (_ | n) hn
    · omega
    exact hN n (by omega)
  | succ n ih =>
    exact ⟨ih h.lower hu,h.diff,fun w =>
      ih (h.deriv w) (fun m x hx => dirDeriv_smooth w (hu m x hx))⟩


theorem pair {w : ℕ → ℂ → G} {p : ℂ → G}
    (h : Converges U k u f) (hw : Converges U k w p) (hU : IsOpen U) :
    Converges U k (fun n z => (u n z,w n z)) (fun z => (f z,p z)) := by
  induction k generalizing u f w p with
  | zero =>
    exact ⟨fun n z hz => (h.smooth n z hz).prodMk (hw.smooth n z hz),
      h.localUniform.prodMk hw.localUniform⟩
  | succ k ih =>
    refine ⟨ih h.lower hw.lower,fun z hz => (h.diff z hz).prodMk (hw.diff z hz),?_⟩
    intro a
    have eq {f : ℂ → E} {g : ℂ → G} {z : ℂ}
        (h₁ : DifferentiableAt ℝ f z) (h₂ : DifferentiableAt ℝ g z) :
        (dirDeriv a f z,dirDeriv a g z) = dirDeriv a (fun t => (f t,g t)) z :=
      (DFunLike.congr_fun (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt).fderiv a).symm
    exact (ih (h.deriv a) (hw.deriv a)).congr hU
      (fun n z hz => eq ((h.smooth n z hz).differentiableAt (by simp))
        ((hw.smooth n z hz).differentiableAt (by simp)))
      (fun z hz => eq (h.diff z hz) (hw.diff z hz))

theorem constant {f : ℂ → E} (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (k : ℕ) :
    Converges U k (fun _ => f) f := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun _ => hf,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
    intro ε hε x _
    exact ⟨univ,univ_mem,Eventually.of_forall (fun _ _ _ => by simpa using hε)⟩
  | succ _ ih =>
    exact ⟨ih hf,fun z hz => (hf z hz).differentiableAt (by simp),
      fun a => ih (fun z hz => dirDeriv_smooth a (hf z hz))⟩

theorem joint (h : Converges U k u f) {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun p : ℕ × ℂ => u p.1 p.2) (atTop ×ˢ 𝓝[U] z) (𝓝 (f z)) :=
  ((h.continuous z hz).tendsto.comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h.localUniform z hz)


/-- Stability under smooth postcomposition. Only smoothness at the images of
the terms and at the limiting image is required. -/
theorem comp (h : Converges U k u f) (hU : IsOpen U) {F : E → G}
    (ht : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ F (u n z))
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ F (f z)) :
    Converges U k (fun n z => F (u n z)) (fun z => F (f z)) := by
  induction k generalizing E with
  | zero =>
    refine ⟨fun n z hz => (ht n z hz).comp z (h.smooth n z hz),
      tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_⟩
    intro z hz
    have hc := (hf z hz).continuousAt.tendsto
    have h₁ := hc.comp ((h.continuous z hz).tendsto.comp
      (tendsto_snd (f := (atTop : Filter ℕ))))
    exact (h₁.prodMk_nhds (hc.comp (h.joint hz))).mono_right (nhds_le_uniformity _)
  | succ k ih =>
    refine ⟨ih h.lower ht hf,
      fun z hz => ((hf z hz).differentiableAt (by simp)).comp z (h.diff z hz),?_⟩
    intro a
    let A : E × E → G := fun p => fderiv ℝ F p.1 p.2
    have ha (p : E × E) (hp : ContDiffAt ℝ ∞ F p.1) : ContDiffAt ℝ ∞ A p :=
      ((hp.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_fst).clm_apply contDiffAt_snd
    have eq {g : ℂ → E} {z : ℂ}
        (h₁ : DifferentiableAt ℝ g z) (h₂ : ContDiffAt ℝ ∞ F (g z)) :
        A (g z,dirDeriv a g z) = dirDeriv a (fun t => F (g t)) z :=
      (DFunLike.congr_fun (fderiv_comp z (h₂.differentiableAt (by simp)) h₁) a).symm
    have h' := ih (F := A) (h.lower.pair (h.deriv a) hU)
      (fun n z hz => ha _ (ht n z hz)) (fun z hz => ha _ (hf z hz))
    exact h'.congr hU
      (fun n z hz => eq ((h.smooth n z hz).differentiableAt (by simp)) (ht n z hz))
      (fun z hz => eq (h.diff z hz) (hf z hz))


theorem one_step {u : ℕ → ℂ → ℝ} {f g : ℂ → ℝ}
    (h : Converges U 0 u f) (hU : IsOpen U)
    (hd : Converges U k (fun n => Δ (u n)) g) :
    Converges U 1 u f := by
  obtain ⟨hf,hd'⟩ := derivative_limit hU h.smooth h.localUniform hd.localUniform
  have hD : Converges U 0 (fun n => fderiv ℝ (u n)) (fderiv ℝ f) :=
    ⟨fun n z hz => (h.smooth n z hz).fderiv_right (by simp),hd'⟩
  refine ⟨h,hf,?_⟩
  intro w
  have hs : ContDiff ℝ ∞ (fun D : ℂ →L[ℝ] ℝ => D w) :=
    contDiff_id.clm_apply contDiff_const
  exact hD.comp (F := fun D => D w) hU (fun _ _ _ => hs.contDiffAt)
    (fun _ _ => hs.contDiffAt)

/-- Interior convergence of the Laplacians through order k gives convergence
of derivatives through order k+1. -/
theorem upgrade {u : ℕ → ℂ → ℝ} {f g : ℂ → ℝ}
    (h : Converges U 0 u f) (hU : IsOpen U)
    (hd : Converges U k (fun n => Δ (u n)) g) :
    Converges U (k+1) u f := by
  induction k generalizing u f g with
  | zero => exact h.one_step hU hd
  | succ k ih =>
    have h₁ := h.one_step hU hd
    refine ⟨ih h hd.lower,h₁.diff,?_⟩
    intro w
    refine ih (h₁.deriv w) (g := dirDeriv w g) ((hd.deriv w).congr hU ?_ (fun _ _ => rfl))
    intro n z hz
    exact (laplace_dirDeriv w (Eventually.mono (hU.mem_nhds hz : ∀ᶠ y in 𝓝 z, y ∈ U)
      (fun y hy => h.smooth n y hy))).symm

theorem laplacian_tendsto {u : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (h : Converges U 2 u f) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun n => Δ (u n) z) atTop (𝓝 (Δ f z)) := by
  have ht (w : ℂ) := ((h.deriv w).deriv w).localUniform.tendsto_at hz
  have hf : ContDiffAt ℝ 2 f z := by simpa using h.regular hU z hz
  rw [laplace_eq_dirDeriv hf]
  exact ((ht 1).add (ht I)).congr' (Eventually.of_forall fun n =>
    (laplace_eq_dirDeriv ((h.smooth n z hz).of_le (by simp))).symm)

end Converges


end Planar
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

