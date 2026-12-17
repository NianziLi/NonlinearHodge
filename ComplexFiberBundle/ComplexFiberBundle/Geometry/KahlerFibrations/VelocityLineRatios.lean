import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameGroups
import ComplexFiberBundle.Geometry.KahlerFibrations.RatioCompactness
import ComplexFiberBundle.Geometry.KahlerFibrations.InfinitesimalLineActions

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
local notation "Z" => Coord n


namespace VelocityFrames

private theorem quotient_bound {v d : ℂ} {t M : ℝ} (ht : 0 < t) (hv : ‖v‖ ≤ M * t) :
    ‖(v / (t : ℂ)) * (1 + (t : ℂ) * d)‖ ≤ M * (1 + t * ‖d‖) := by
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have h := norm_add_le (1 : ℂ) ((t : ℂ) * d)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  exact mul_le_mul ((div_le_iff₀ ht).mpr hv) h (norm_nonneg _)
    (nonneg_of_mul_nonneg_left ((norm_nonneg v).trans hv) ht)

private theorem quotient_eq {a b h k w t : ℂ} (ht : t ≠ 0) (hk : k ≠ 0) (he : b * k = h * a) :
    (w * b - 1) / t - (w * a - 1) / t =
      ((h / k - 1) / t) * (1 + t * ((w * a - 1) / t)) := by
  have h1 : w * b = h / k * (w * a) := by
    rw [div_mul_eq_mul_div,eq_div_iff hk,mul_assoc,he]
    ring
  rw [h1,mul_div_cancel₀ _ ht]
  ring

variable {I : Type*} {V K : I → Set Y} {a : I → ι} {g : ℕ → Bihol n Y}
    {r : ℕ → ℝ} {M : ℝ}

/-- Choosing one fixed normalization on each component, take a common
subsequence of the normalized differences of the diagonal lift multipliers.
The limits solve the infinitesimal frame-change equation on the compact cores. -/
theorem coefficients [CompactSpace Y] [Finite I]
    (L : LineAtlas n Y ι) (hg : ∀ m, g m ∈ polarizedGroup L)
    (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m)
    (hV : ∀ i, IsOpen (V i)) (hK : ∀ i, IsCompact (K i)) (sub : ∀ i, K i ⊆ V i)
    (cov : ∀ y, ∃ i, y ∈ interior (K i))
    (ha : ∀ i, V i ⊆ L.U (a i)) (hM : 0 ≤ M)
    (lim : ∀ᶠ m in atTop, (∀ i, ∀ y ∈ V i, (g m).e y ∈ L.U (a i)) ∧
      ∀ i l, ∀ y ∈ V i ∩ V l,
        ‖L.τ (a l) (a i) ((g m).e y) / L.τ (a l) (a i) y - 1‖ ≤ M * r m)
    (η : ι → ι → Y → ℂ)
    (hη : ∀ i j y, y ∈ L.U i → y ∈ L.U j →
      Tendsto (fun m => (L.τ i j ((g m).e y) / L.τ i j y - 1) / (r m : ℂ)) atTop (𝓝 (η i j y))) :
    ∃ b : I → Y → ℂ,
      (∀ i, ∀ y ∈ interior (K i), MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) (b i) y) ∧
      ∀ i j, ∀ y ∈ interior (K i) ∩ interior (K j), b j y - b i y = η (a i) (a j) y := by
  classical
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  let z := fun y : Y => Classical.choose
    (show (connectedComponent y).Nonempty from ⟨y,mem_connectedComponent⟩)
  have hz (y) : z y ∈ connectedComponent y := Classical.choose_spec
    (show (connectedComponent y).Nonempty from ⟨y,mem_connectedComponent⟩)
  have same (y w) (hw : w ∈ connectedComponent y) : z w = z y := by
    unfold z
    congr 1
    exact congrArg (fun S : Set Y => fun t => t ∈ S) (connectedComponent_eq hw).symm
  choose p hp using fun y => cov y
  have hmark (y) : y ∈ V (p y) := sub _ (interior_subset (hp _))
  change ∀ m, ∃ F, HolLift L (g m) F at hg
  choose F hF using hg
  let f := fun m i => F m (a i) (a i)
  let w := fun m y => (f m (p (z y)) (z y))⁻¹
  let d := fun m i y => (w m y * f m i y - 1) / (r m : ℂ)
  have hzero (y) : ∀ᶠ m in atTop, d m (p (z y)) (z y) = 0 := by
    filter_upwards [lim] with m hm
    have hn : f m (p (z y)) (z y) ≠ 0 :=
      (hF m).1 _ _ _ (ha _ (hmark _)) (hm.1 _ _ (hmark _))
    dsimp only [d,w]
    rw [same y _ (hz y),inv_mul_cancel₀ hn,sub_self,zero_div]
  have hr (m) : (r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos m).ne'
  have he : ∀ᶠ m in atTop, ∀ i l, ∀ y ∈ V i ∩ V l, d m i y - d m l y =
      ((L.τ (a l) (a i) ((g m).e y) / L.τ (a l) (a i) y - 1) / (r m : ℂ)) *
        (1 + (r m : ℂ) * d m l y) := by
    filter_upwards [lim] with m hm
    intro i l y h
    exact quotient_eq (hr m) (L.nonzero _ _ _ (ha l h.2) (ha i h.1))
      ((hF m).2.2 _ _ _ _ _ (ha l h.2) (hm.1 l y h.2) (ha i h.1) (hm.1 i y h.1))
  have hol : ∀ᶠ m in atTop, ∀ i, ∀ y ∈ V i,
      MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) (d m i) y := by
    filter_upwards [lim] with m hm
    intro i y hy
    obtain ⟨c,hc⟩ := patchCover (n := n) y
    obtain ⟨hx,he',hd⟩ := readSpec c hc
    have hf := (hF m).2.1 (a i) (a i) c _ hx (he'.symm ▸ ha i hy) (he'.symm ▸ hm.1 i y hy)
    have h1 := ((contDiffAt_const (c := w m y)).mul hf).sub (contDiffAt_const (c := (1 : ℂ)))
    have h2 := h1.div (contDiffAt_const (c := (r m : ℂ))) (hr m)
    apply ((h2.differentiableAt (by simp)).mdifferentiableAt.comp y hd).congr_of_eventuallyEq
    filter_upwards [c.openImage.eventually_mem hc,isOpen_connectedComponent.eventually_mem
      (mem_connectedComponent (x := y))] with x hxc hxy
    change d m i x = (w m y * f m i (c.param (reader c x)) - 1) / (r m : ℂ)
    dsimp only [d,w]
    rw [(readSpec c hxc).2.1,same y x hxy]
  have hbd : ∀ᶠ m in atTop, ∀ i l, ∀ y ∈ V i ∩ V l,
      ‖d m i y - d m l y‖ ≤ M * (1 + r m * ‖d m l y‖) := by
    filter_upwards [lim,he] with m hm he'
    intro i l y h
    rw [he' i l y h]
    exact quotient_bound (pos m) (hm.2 i l y h)
  obtain ⟨φ,hφ,b,hb⟩ := ratio_compactness_components (n := n) (u := d) hV hK sub cov ht pos hM
    (fun y => ⟨z y,hz y,p (z y),hmark _,hzero y⟩) (hol.and hbd)
  refine ⟨b,fun i => (hb i).2,?_⟩
  intro i j y hy
  have hi := sub i (interior_subset hy.1)
  have hj := sub j (interior_subset hy.2)
  have hdi := (hb i).1.tendsto_at (interior_subset hy.1)
  have hdj := (hb j).1.tendsto_at (interior_subset hy.2)
  have ht' : Tendsto (fun m => (r (φ m) : ℂ)) atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto 0).comp (ht.comp hφ.tendsto_atTop)
    rw [Complex.ofReal_zero] at hc
    exact hc
  have hf : Tendsto (fun m => 1 + (r (φ m) : ℂ) * d (φ m) i y) atTop (𝓝 1) := by
    simpa only [zero_mul,add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add (ht'.mul hdi)
  have ha' := (hη _ _ y (ha i hi) (ha j hj)).comp hφ.tendsto_atTop
  apply tendsto_nhds_unique (hdj.sub hdi)
  have hs := ha'.mul hf
  rw [mul_one] at hs
  exact hs.congr' ((hφ.tendsto_atTop.eventually he).mono fun _ e => (e j i y ⟨hj,hi⟩).symm)

end VelocityFrames

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
